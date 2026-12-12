"""Residual Gram sketch and centered variance on old and fresh Pythia passages."""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np
from joint_qk import maps,residual_factors,grouped_budget,output_bound
from residual_covariance import covariance_budget,centered_variance_bound,range_variance
from kernel import direct
from pythia_trace import trace
from recurrence import power_mixture


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--assets',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    from safetensors.numpy import load_file
    from tokenizers import Tokenizer
    root=Path('research/causal-kernel')
    old=json.loads((root/'pythia-trace-result.json').read_text())
    def sha(p):
        return hashlib.sha256(p.read_bytes()).hexdigest()
    assert sha(args.assets/'model.safetensors')==old['weights_sha256']
    tok_bytes=(args.assets/'tokenizer.json').read_bytes()
    assert hashlib.sha1(f'blob {len(tok_bytes)}\0'.encode()+tok_bytes).hexdigest()==old['source_blobs']['tokenizer.json']
    weights=load_file(args.assets/'model.safetensors')
    tok=Tokenizer.from_file(str(args.assets/'tokenizer.json'))
    text=(args.assets/'1342.txt').read_text(encoding='utf-8-sig')
    marker='It is a truth universally acknowledged'
    fresh=tok.encode(text[text.index(marker):],add_special_tokens=False).ids[:256]
    assert len(fresh)==256
    cal=trace(weights,old['config'],old['token_ids']['calibration'])
    n=256
    a,w=power_mixture(n,32.,1e-5)
    lag=np.arange(n)
    g=(a[None,:]**lag[:,None])@w
    env=np.where(lag[:,None]>=lag[None,:],g[np.maximum(0,lag[:,None]-lag[None,:])],0)
    rows=[]
    for name,ids in [('old',old['token_ids']['evaluation']),('fresh',fresh)]:
        ev=trace(weights,old['config'],ids)
        for l in range(ev.shape[0]):
            for h in range(ev.shape[3]):
                cq,ck,_=cal[l,:,:,h,:]
                q,k,v=ev[l,:,:,h,:]
                u,z=maps(cq,ck,8,'interaction')
                c,d=residual_factors(u,z)
                qp,kp=q@u,k@z
                amp=qp@kp.T
                exact=q@k.T
                ref=direct(q.astype(complex),k.astype(complex),v,g)
                y=direct(qp.astype(complex),kp.astype(complex),v,g)
                err=abs(ref-y)
                ww=env*amp**2
                dp=ww.sum(axis=1)
                exact_b=np.sum(env*(exact-amp)**2,axis=1)
                var=np.einsum('ts,tsm->tm',ww,(v[None,:,:]-y[:,None,:])**2)
                cap=np.maximum.accumulate(abs(v),axis=0)+abs(y)
                coarse=range_variance(y,dp,v,1e-9)
                np.testing.assert_array_less(var,coarse+1e-8*np.maximum(1.,var))
                group=grouped_budget(q,k,c,d,a,w,1)
                # Residual energies can be large in trained heads. Record
                # actual comparison discrepancies, use a relative test slack.
                scale=np.maximum(1.,exact_b)
                fact_b=np.sum(env*((q@c)@(k@d).T)**2,axis=1)
                row={'passage':name,'layer':l,'head':h,'rms_error':float(np.sqrt(np.mean(err**2))),
                     'actual':float(np.mean(err.max(axis=1)<=.01)),
                     'max_residual_energy':float(exact_b.max()),
                     'factor_relative_discrepancy':float(np.max(abs(fact_b-exact_b)/scale)),
                     'methods':[]}
                for r in (0,4,8,16,32):
                    lower_excess=upper_deficit=0.
                    if r==0:
                        b=group
                        size=len(a)*q.shape[1]*8
                    else:
                        low,up,size=covariance_budget(q@c,k@d,a,w,r)
                        lower_excess=float(np.maximum(0.,(low-exact_b)/scale).max())
                        upper_deficit=float(np.maximum(0.,(exact_b-up)/scale).max())
                        assert lower_excess<=1e-9, (name,l,h,r,lower_excess)
                        assert upper_deficit<=1e-9, (name,l,h,r,upper_deficit)
                        b=np.minimum(group,up)
                        if r==32:
                            np.testing.assert_allclose(up,exact_b,atol=1e-8,rtol=1e-8)
                    bound=output_bound(y,dp,b,v,1e-9)
                    vb=np.minimum(bound,centered_variance_bound(dp,b,var,cap,1e-9))
                    rb=np.minimum(bound,centered_variance_bound(dp,b,coarse,cap,1e-9))
                    assert np.all(err<=rb+1e-10)
                    assert np.all(err<=bound+1e-10)
                    assert np.all(err<=vb+1e-10)
                    row['methods'].append({'rank':r,'state_bytes':size,
                         'accepted':int(np.sum(bound.max(axis=1)<=.01)),
                         'variance_accepted':int(np.sum(vb.max(axis=1)<=.01)),
                         'range_accepted':int(np.sum(rb.max(axis=1)<=.01)),
                         'range_median_bound':float(np.median(rb.max(axis=1))),
                         'lower_relative_excess':lower_excess,'upper_relative_deficit':upper_deficit,
                         'median_bound':float(np.median(bound.max(axis=1))),
                         'variance_median_bound':float(np.median(vb.max(axis=1)))})
                rows.append(row)
        print(name,'actual median',np.median([r['actual'] for r in rows if r['passage']==name]),flush=True)
        for i in range(5):
            rr=[r['methods'][i] for r in rows if r['passage']==name]
            print(name,rr[0]['rank'],rr[0]['state_bytes'],sum(x['accepted'] for x in rr),
                  sum(x['variance_accepted'] for x in rr),sum(x['range_accepted'] for x in rr),
                  np.median([x['median_bound'] for x in rr]),
                  np.median([x['variance_median_bound'] for x in rr]),flush=True)
    args.output.write_text(json.dumps({'model_revision':old['revision'],'weights_sha256':old['weights_sha256'],
         'fresh_text_url':'https://www.gutenberg.org/cache/epub/1342/pg1342.txt',
         'fresh_text_sha256':sha(args.assets/'1342.txt'),'fresh_ids':fresh,'marker':marker,
         'n':n,'modes':len(a),'map_rank':8,'numpy':np.__version__,'rows':rows},indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
