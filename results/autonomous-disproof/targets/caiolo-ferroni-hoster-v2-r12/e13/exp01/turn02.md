```python
from pathlib import Path
import sys, time, json
work = Path("/tmp/three_pairs_xrholsnm")
sys.path.insert(0,str(work))
from study import *

def run(p, stage):
    key = ''.join(str(a)+str(b) for a,b in p) + f'-{stage}'
    dest = work / (key+'.json')
    if dest.exists():
        return
    base,exc,_ = columns(p)
    k,e = standard(base+exc[:stage])
    assert k == sum(a+b for a,b in p)
    start = time.monotonic()
    f = flags(k,e)
    assert f[1] == len(base)+stage
    results = []
    for r in range(7,k+1):
        gam,v,z,ok,cuts = analyze(f,r)
        results.append([r,gam,list(map(int,v)),z,bool(ok),list(map(int,cuts))])
    dest.write_text(json.dumps(dict(profile=p,stage=stage,flags=f,results=results)))
    print(key,"columns",f[1],"results",results,"seconds",round(time.monotonic()-start,1),flush=True)

start = time.monotonic()
for n in (7,8):
    for p in sorted(profiles(n), key=lambda p: sum(columns(p)[2])):
        for stage in range(3):
            if time.monotonic()-start > 235:
                print("checkpoint",flush=True)
                raise SystemExit
            run(p,stage)
```
