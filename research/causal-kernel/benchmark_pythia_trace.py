"""Trained-model activation pilot, without changing the model's softmax."""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np
from benchmark_adaptive_sketch import evaluate
from coupled_sketch import coupled_attention
from directional_sketch import directional_attention
from kernel import direct
from pythia_trace import trace
from recurrence import power_mixture


REV='cf967c0a9a04383db6f7b1108d86b2962634b4ac'
WEIGHTS_SHA='116a02532db461f91386a5b20f942ff2c8d4de7341e21b55caafc3d7b25f49a1'
BLOBS={'config.json':'d79c7e3f60eb0966575057b690330e3d6d4fcd5c',
       'tokenizer.json':'eb39a3d940ed41b696b46287f39ba3b76aad03f6'}
TEXTS={'calibration':('11.txt','Alice was beginning to get very tired'),
       'evaluation':('84.txt','You will rejoice to hear that no disaster')}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def energy(x,u):
    total=float(np.sum(abs(x)**2))
    return float(np.sum(abs(x@u)**2)/total) if total else 1.


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--assets',type=Path,required=True)
    parser.add_argument('--output-dir',type=Path,required=True)
    args=parser.parse_args()
    import safetensors
    from safetensors.numpy import load_file
    import tokenizers
    from tokenizers import Tokenizer
    assets=args.assets
    out=args.output_dir
    assert digest(assets/'model.safetensors')==WEIGHTS_SHA
    for name,expected in BLOBS.items():
        data=(assets/name).read_bytes()
        assert hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()==expected
    config=json.loads((assets/'config.json').read_text())
    weights=load_file(assets/'model.safetensors')
    tok=Tokenizer.from_file(str(assets/'tokenizer.json'))
    n=256
    ids={}
    texts={}
    traces={}
    prefix_errors={}
    for label,(name,marker) in TEXTS.items():
        text=(assets/name).read_text(encoding='utf-8-sig')
        body=text[text.index(marker):]
        ids[label]=tok.encode(body,add_special_tokens=False).ids[:n]
        assert len(ids[label])==n
        texts[label]={'url':f'https://www.gutenberg.org/cache/epub/{name[:-4]}/pg{name}',
                      'sha256':digest(assets/name),'start_marker':marker}
        t=trace(weights,config,ids[label])
        prefix=trace(weights,config,ids[label][:64])
        diff=float(np.max(abs(t[:,:,:64]-prefix)))
        assert diff<1e-9
        traces[label]=t
        prefix_errors[label]=diff
    cal,ev=traces['calibration'],traces['evaluation']
    a,w=power_mixture(n,32.,1e-5)
    g=(a[None,:]**np.arange(n)[:,None])@w
    stats=[]
    pilot=[]
    fixtures={}
    for l in range(ev.shape[0]):
        for h in range(ev.shape[3]):
            q,k,v=ev[l,:,:,h,:]
            _,ck,cv=cal[l,:,:,h,:]
            q,k=q.astype(complex),k.astype(complex)
            frame=np.linalg.svd(ck.T,full_matrices=False)[0]
            ref=direct(q,k,v,g)
            rms=np.sqrt(np.mean(v**2,axis=0))
            std=np.std(v,axis=0)
            ratio=np.divide(std,rms,out=np.zeros_like(std),where=rms>0)
            row={'layer':l,'head':h,'value_std_over_rms_median':float(np.median(ratio)),
                 'value_near_constant_channels':int(np.sum(ratio<=.1)),
                 'value_rms':float(np.sqrt(np.mean(v**2))),
                 'reference_rms':float(np.sqrt(np.mean(ref**2))),'ranks':[]}
            for r in (4,8,16):
                u=frame[:,:r]
                approx=direct(q@u,k@u,v,g)
                err=abs(approx-ref)
                row['ranks'].append({'rank':r,'key_retained_energy':energy(k,u),
                                     'query_retained_energy':energy(q,u),
                                     'max_error':float(err.max()),
                                     'rms_error':float(np.sqrt(np.mean(err**2))),
                                     'rows_within_0_01':float(np.mean(err.max(axis=1)<=.01))})
            stats.append(row)
            if (l,h) not in ((0,0),(5,0)):
                continue
            fixtures[f'cal_l{l}_h{h}']=cal[l,:,:,h,:]
            fixtures[f'eval_l{l}_h{h}']=ev[l,:,:,h,:]
            r=8
            groups=(8,24)
            # Fixed calibration-only anchors, shared across value coordinates.
            anchors=tuple(float(x) for x in np.quantile(cv,[.1,.5,.9]))
            yy,lo,hi,raw,info=directional_attention(q,k,v,a,w,r,frame,groups)
            cy,cl,ch,ci=coupled_attention(q,k,v,a,w,r,frame,groups,anchors)
            assert np.all(cl>=lo-1e-9) and np.all(ch<=hi+1e-9)
            # evaluate() checks reference enclosure to 1e-10 numerical slack.
            p={'layer':l,'head':h,'rank':r,'anchors':anchors,
               'directional':evaluate(yy,lo,hi,ref),'coupled':evaluate(cy,cl,ch,ref),
               'raw_max_error':float(abs(raw-ref).max()),'directional_bytes':info['state_bytes'],
               'coupled_bytes':ci['state_bytes'],'inconsistent_coordinates':ci['inconsistent_coordinates']}
            pilot.append(p)
            print(json.dumps(p),flush=True)
    result={'model':'EleutherAI/pythia-14m','revision':REV,'weights_sha256':WEIGHTS_SHA,
            'source_blobs':BLOBS,'config':config,'texts':texts,'token_ids':ids,
            'numpy':np.__version__,'safetensors':safetensors.__version__,
            'tokenizers':tokenizers.__version__,'trace_dtype':'float64',
            'shape':list(ev.shape),'prefix_errors':prefix_errors,
            'envelope':{'tau':32.,'mixture_tolerance':1e-5,'modes':len(a),'eps':1e-9},
            'all_heads':stats,'pilot':pilot,
            'note':'NumPy independent FP64 forward from trained FP16 weights; official Transformers parity not established. Research kernel replaces softmax only in offline analysis, never in the captured forward.'}
    out.mkdir(parents=True,exist_ok=True)
    (out/'pythia-trace-result.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
    np.savez_compressed(out/'pythia-trace-selected.npz',**fixtures)
    print('SHAPE',ev.shape,'PREFIX_ERRORS',prefix_errors)
    print('HEADS',len(stats),'NEAR_CONSTANT_CHANNELS',sum(x['value_near_constant_channels'] for x in stats))
    for r in (4,8,16):
        entries=[x['ranks'][(4,8,16).index(r)] for x in stats]
        print('RANK',r,{k:[float(np.min([e[k] for e in entries])),
                           float(np.median([e[k] for e in entries])),
                           float(np.max([e[k] for e in entries]))]
                         for k in ('key_retained_energy','query_retained_energy','rms_error','rows_within_0_01')})


if __name__=='__main__':
    main()
