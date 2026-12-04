```python
from pathlib import Path
import sys, time, pickle, shutil
work = Path("/tmp/stellation_53uk264e")
sys.path.insert(0,str(work))
from study import *
print("native compiler:", shutil.which("g++") or shutil.which("clang++"), flush=True)
src2 = r'''
from study import *
from pathlib import Path
work = Path(__file__).parent

def batch(n, start=0, stop=None, budget=240):
    P = pickle.loads((work/f"P{n}.pk").read_bytes())
    stop = len(P) if stop is None else min(len(P),stop)
    h = Counter()
    bysep = Counter()
    boundary = Counter()
    hardest = None
    t = time.monotonic()
    for j in range(start,stop):
        F = P[j]
        R = list(map(set,rotations(F)))
        sep = sum(len(R[a]&R[b])-2 for a in range(n) for b in R[a] if a<b)//3
        assert sep>=0
        for B,T in disks(F):
            k,M = cover(B,T)
            if M is not None:
                obj=(n,j,B,T,M)
                (work/'candidate.pk').write_bytes(pickle.dumps(obj))
                print("CANDIDATE",obj,flush=True)
                return
            h[k] += 1
            bysep[bool(sep),'cores']+=1
            bysep[bool(sep),'markings']+=1<<len(T)
            boundary[len(B)] += 1
            if hardest is None or k>hardest[0]: hardest=(k,j,B,T)
        if time.monotonic()-t>budget: break
    stats=(n,start,j+1,h,bysep,boundary,hardest)
    (work/f'stats{n}_{start}_{j+1}.pk').write_bytes(pickle.dumps(stats))
    print("order",n,"parent interval",[start,j+1],"seconds",round(time.monotonic()-t,2),
          "cores",sum(h.values()),"hist",sorted(h.items()),"split",dict(bysep),
          "boundary",dict(boundary),"hardest",hardest,flush=True)
'''
(work/"batchstudy.py").write_text(src2)
from batchstudy import batch
P = pickle.loads((work/"P10.pk").read_bytes())
t = time.monotonic()
P = gen(P)
assert len(P)==1249
(work/"P11.pk").write_bytes(pickle.dumps(P))
print("generated",len(P),"seconds",round(time.monotonic()-t,2),flush=True)
batch(11,budget=max(10,265-(time.monotonic()-t)))
```
