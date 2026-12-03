```python
from pathlib import Path
import sys, time, pickle, shutil
from collections import Counter

p = Path("/home/runner/work/_temp/w/guard-disks-wjnls5md/experiment.py")
assert p.is_file(), "The previous experiment module is unavailable"
sys.path.insert(0,str(p.parent))
import experiment as e

helper = r'''
from experiment import *
from pathlib import Path
import pickle
base = Path(__file__).parent

def spheres_at(n):
    f=base/("sphere%d.pkl"%n)
    if f.exists():
        with f.open("rb") as s: return pickle.load(s)
    spheres=[K4] if n==4 else grow(spheres_at(n-1))
    assert len(spheres)==sphere_counts[n]
    with f.open("wb") as s: pickle.dump(spheres,s,protocol=5)
    return spheres

def adjacent3(D,o):
    return sum(len(D[v])==len(D[o[i-1]])==3 for i,v in enumerate(o))

def batch(spheres,offset=0):
    hist=Counter(); pairs=Counter(); widths=Counter()
    masks=0; best=None; bestpair=None
    for j,R in enumerate(spheres,offset):
        for D,F,o in disks(R):
            s=cover(D,F,o)
            if isinstance(s,dict):
                (base/"candidate.json").write_text(json.dumps(s))
                print("CANDIDATE",json.dumps(s),flush=True)
                raise SystemExit
            h=len(F); a=adjacent3(D,o)
            hist[s]+=1; pairs[a]+=1; widths[len(o)]+=1; masks+=1<<h
            item=(s,j,D,F,o)
            if best is None or s>best[0]: best=item
            if a and (bestpair is None or s>bestpair[0]): bestpair=item
    return hist,pairs,widths,masks,best,bestpair
'''
(p.parent/"expbatch.py").write_text(helper,encoding="ascii")
import expbatch as b
t=time.monotonic()
ss=b.spheres_at(12)
print("sphere generation seconds",round(time.monotonic()-t,2),"native tools",
      {x:shutil.which(x) for x in ("plantri","g++","geng","drat-trim")},flush=True)
r=b.batch(ss)
with (p.parent/"all11.pkl").open("wb") as f: pickle.dump(r,f,protocol=5)
hist,pairs,widths,masks,best,bestpair=r
print("COMPLETE core 11 spheres",len(ss),"disks",sum(hist.values()),"markings",masks,
      "witnesses",sum(k*v for k,v in hist.items()),"cover histogram",sorted(hist.items()),
      "adjacent-degree-3 boundary edge histogram",sorted(pairs.items()),
      "boundary lengths",sorted(widths.items()),
      "largest witness count on disks with adjacent 3s",bestpair[:2],
      "seconds",round(time.monotonic()-t,2),flush=True)
```
