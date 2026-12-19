```python
from pathlib import Path
from collections import Counter
import pickle

work = Path("mac_slope_j6ge2d1i")
exec((work / "engine.py").read_text())

screen = r'''
from functools import cache
from itertools import groupby
from math import comb, factorial
from collections import Counter

@cache
def bern_weights(p, delta):
    return tuple(delta**(p-r) * (delta+1)**r for r in range(p+1))

def screen_pair(l, m, jet):
    n = sum(l)
    D = len(jet)-1
    layers = [(p, [(a,col[n-1-p]) for a,col in enumerate(jet) if col[n-1-p]])
              for p in reversed(range(n))]
    layers = [(p,h) for p,h in layers if h]
    result = []
    for i in range(D+1):
        for p,h in layers:
            b = [0]*(p+1)
            for a,v in h:
                if a>i:
                    break
                for r,w in enumerate(bern_weights(p,i-a)):
                    b[r] += v*w
            if not any(b):
                # Vanishing of sum h_a (x-a)^p kills all its derivatives,
                # hence every lower k-power from this same binomial layer.
                continue
            assert i<D, (l,m,'uncancelled exterior chamber',p,b)
            status = '+' if min(b)>=0 else '-' if max(b)<=0 else '?'
            result.append((i,p,status,tuple(b)))
            break
        else:
            if i<D:
                result.append((i,-1,'0',()))
    return result

def summarize(jets):
    counts, degrees, exceptional = Counter(), Counter(), []
    for (l,m),jet in jets.items():
        rr = screen_pair(l,m,jet)
        for i,p,status,b in rr:
            counts[status] += 1
            if status!='0':
                degrees[p] += 1
            if status in ('?','-'):
                exceptional.append((l,m,i,p,status,b))
        if len(jets)==1:
            print("chambers (inclusive integer left endpoints, k-degree, sign):",
                  [(v[0][0],v[-1][0],p,s)
                   for (p,s),g in groupby(rr,key=lambda v:v[1:3])
                   for v in [list(g)]],flush=True)
    print("counts",dict(counts),"nonzero leading degrees",sorted(degrees.items()),
          "exceptional examples",exceptional[:2],flush=True)
    return counts,degrees,exceptional
'''
(work / "screen.py").write_text(screen)
exec(screen)
special = {15:((6,4,4,1),(5,4,3,2,1)),
           19:((7,5,5,2),(5,4,4,3,3))}
for n in (10,11,12,15,19):
    dest = work / f"{n}.pkl"
    jets = pickle.loads(dest.read_bytes()) if dest.exists() else run(n,only=special.get(n),dest=dest)
    print("screen",n,"dominance pairs",len(jets),flush=True)
    result = summarize(jets)
    (work / f"screen{n}.pkl").write_bytes(pickle.dumps(result))
```
