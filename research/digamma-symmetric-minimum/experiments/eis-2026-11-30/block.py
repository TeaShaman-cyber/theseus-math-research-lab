import json
from pathlib import Path
import numpy as np
from fit import FILES, FAMILIES, read, fit, design, metrics
meta=json.loads(Path('metadata.json').read_text())
out={}
for name in FILES:
    w,z,sha=read(name,meta)
    test=(np.arange(len(w))>=len(w)//3)&(np.arange(len(w))<2*len(w)//3)
    report={'sha256':sha,'n_train':int(sum(~test)),'n_holdout':int(sum(test)),'models':{}}
    for kind in FAMILIES:
        p,c,ws,n_ok,n_starts,score=fit(kind,w[~test],z[~test])
        pred=design(kind,w,p,ws)@c
        report['models'][kind]={'nonlinear':p.tolist(),'linear_ohm':c.tolist(),'inductance_H':float(c[1]/ws),'converged':n_ok,'starts':n_starts,'train':metrics(pred[~test],z[~test]),'holdout':metrics(pred[test],z[test])}
    out[name]=report
    print(name,{k:round(100*v['holdout']['relative_rmse'],4) for k,v in report['models'].items()},flush=True)
Path('block-results.json').write_text(json.dumps(out,indent=2,allow_nan=False))
