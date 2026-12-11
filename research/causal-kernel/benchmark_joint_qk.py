"""Held-out comparison of key PCA, joint PCA, and interaction SVD."""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np
from joint_qk import maps, residual_factors, residual_budget, output_bound, grouped_budget
from kernel import direct
from recurrence import power_mixture,recurrent_attention
from pythia_trace import trace


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weights',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    from safetensors.numpy import load_file
    old=json.loads(Path('research/causal-kernel/pythia-trace-result.json').read_text())
    assert hashlib.sha256(args.weights.read_bytes()).hexdigest()==old['weights_sha256']
    weights=load_file(args.weights)
    cal=trace(weights,old['config'],old['token_ids']['calibration'])
    ev=trace(weights,old['config'],old['token_ids']['evaluation'])
    with np.load('research/causal-kernel/pythia-trace-selected.npz',allow_pickle=False) as archive:
        for l in (0,5):
            np.testing.assert_array_equal(cal[l,:,:,0,:],archive[f'cal_l{l}_h0'])
            np.testing.assert_array_equal(ev[l,:,:,0,:],archive[f'eval_l{l}_h0'])
    n=ev.shape[2]
    a,w=power_mixture(n,32.,1e-5)
    g=(a[None,:]**np.arange(n)[:,None])@w
    ix=np.arange(n)
    env=np.where(ix[:,None]>=ix[None,:],g[np.maximum(0,ix[:,None]-ix[None,:])],0)
    rows=[]
    for l in range(ev.shape[0]):
        for h in range(ev.shape[3]):
            cq,ck,_=cal[l,:,:,h,:]
            q,k,v=ev[l,:,:,h,:]
            ref=direct(q.astype(complex),k.astype(complex),v,g)
            exact=q@k.T
            calib=cq@ck.T
            for r in (4,8,16):
                for method in ('keys','joint','interaction'):
                    u,z=maps(cq,ck,r,method)
                    qp,kp=q@u,k@z
                    amp=qp@kp.T
                    y=direct(qp.astype(complex),kp.astype(complex),v,g)
                    err=abs(y-ref)
                    c,d=residual_factors(u,z)
                    dp=np.sum(env*amp**2,axis=1)
                    actual_b=np.sum(env*(exact-amp)**2,axis=1)
                    b=residual_budget(q,k,c,d,a,w)
                    bound=output_bound(y,dp,b,v,1e-9)
                    assert np.all(actual_b<=b+1e-8)
                    assert np.all(err<=bound+1e-10)
                    row={'layer':l,'head':h,'rank':r,'method':method,
                         'calibration_relative_amplitude_error':float(np.linalg.norm(calib-(cq@u)@(ck@z).T)/np.linalg.norm(calib)),
                         'heldout_relative_amplitude_error':float(np.sqrt(np.sum(env*(exact-amp)**2)/np.sum(env*exact**2))),
                         'output_rms':float(np.sqrt(np.mean(err**2))),
                         'max_error':float(err.max()),
                         'rows_within_tol':float(np.mean(err.max(axis=1)<=.01)),
                         'accepted':float(np.mean(bound.max(axis=1)<=.01)),
                         'median_bound':float(np.median(bound.max(axis=1))),
                         'map_norms':[float(np.linalg.norm(u,2)),float(np.linalg.norm(z,2))],
                         'residual_norm':float(np.linalg.norm(np.eye(q.shape[1])-u@z.T,2))}
                    row['groups']=[]
                    for size in (8,4,1):
                        bb=grouped_budget(q,k,c,d,a,w,size)
                        gb=output_bound(y,dp,bb,v,1e-9)
                        assert np.all(actual_b<=bb+1e-8)
                        assert np.all(bb<=b+1e-8)
                        assert np.all(err<=gb+1e-10)
                        row['groups'].append({'block_size':size,
                                              'median_bound':float(np.median(gb.max(axis=1))),
                                              'accepted':float(np.mean(gb.max(axis=1)<=.01)),
                                              'energy_state_bytes':len(a)*((q.shape[1]+size-1)//size)*8})
                    if (l,h)==(0,0):
                        ys,info=recurrent_attention(qp.astype(complex),kp.astype(complex),v,a,w)
                        assert info['guard_rows']==0
                        np.testing.assert_allclose(ys,y,atol=1e-10)
                        row['recurrent_state_bytes']=info['state_bytes']
                        row['fixed_maps_and_budget_bytes']=u.nbytes+z.nbytes+c.nbytes+d.nbytes+a.nbytes+v.shape[1]*8
                    rows.append(row)
    result={'source_revision':old['revision'],'weights_sha256':old['weights_sha256'],
            'trace_fixture_sha256':hashlib.sha256(Path('research/causal-kernel/pythia-trace-selected.npz').read_bytes()).hexdigest(),
            'numpy':np.__version__,'n':n,'modes':len(a),'rows':rows}
    args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
    for r in (4,8,16):
        for method in ('keys','joint','interaction'):
            rr=[x for x in rows if x['rank']==r and x['method']==method]
            print(r,method,{k:float(np.median([x[k] for x in rr])) for k in (
                'calibration_relative_amplitude_error','heldout_relative_amplitude_error',
                'output_rms','rows_within_tol','accepted','median_bound','residual_norm')})
    for r in (4,8,16):
        rr=[x for x in rows if x['rank']==r]
        for metric in ('output_rms','heldout_relative_amplitude_error'):
            base={(x['layer'],x['head']):x[metric] for x in rr if x['method']=='keys'}
            print('wins',r,metric,sum(x[metric]<base[x['layer'],x['head']] for x in rr if x['method']=='interaction'))


if __name__=='__main__':
    main()
