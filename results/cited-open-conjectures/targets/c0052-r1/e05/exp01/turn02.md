```python
from pathlib import Path
from time import monotonic
from collections import Counter
import sys

work = Path("/tmp/schett_pencils_nxwpae8g")
sys.path.insert(0, str(work))
import experiment as E

source = r'''
from experiment import *
from math import comb
from time import monotonic

def variations(a):
    signs = [v > 0 for v in a if v]
    return sum(x != y for x,y in zip(signs,signs[1:]))

def certify(A):
    p = discriminant(A)                  # ascending powers of v = w²
    if any(p):
        while p[-1] == 0:
            p.pop()
    if any(p) and variations(p) == 0:
        method,pts,k = "Descartes", [1], 0
    elif any(p):
        # Descartes on (0,1) and (1,infinity) in v:
        # (1+x)^d p(x/(1+x)) and p(1+x), respectively.
        d = len(p)-1
        left = [sum(p[j]*comb(d-j,i-j) for j in range(i+1)) for i in range(d+1)]
        right = [sum(p[j]*comb(j,i) for j in range(i,d+1)) for i in range(d+1)]
        if sum(p) != 0 and variations(left) == variations(right) == 0:
            method,pts,k = "split Descartes", [1], 0
        else:
            method = "isolation"
            pts,k = chambers(exceptional(A,p))
    else:
        method = "generic squarefree"
        pts,k = chambers(exceptional(A,p))
    allcounts = []
    for u in pts:
        P = S.Poly.from_list(line(A,u),s,domain=S.QQ)
        d,V = sturm(P)
        allcounts.append((u,d,V))
        if V[0]-V[1] < d:
            return False,method,k,allcounts,p
    return True,method,k,allcounts,p

def exhaustive(N, start=0, budget=125):
    # Removing a cut immediately after the first vertex does not change F:
    # B_r(x) = [u^(r-1)]YZ = B_(r-1)(B_1(x)) for r >= 2.
    # The untested trailing singletons have certified parents at the preceding N.
    tick = monotonic()
    stats = Counter()
    for idx,alpha in enumerate(a for a in comps(N) if a[0]>=2 and a[-1]>=2):
        if idx < start:
            continue
        if monotonic()-tick > budget:
            print("PARTIAL",N,"restart index",idx,dict(stats),flush=True)
            return idx
        ok,method,k,counts,p = certify(H(alpha))
        stats[method] += 1
        stats["positive critical"] += k
        stats["zero critical"] += int(p[0]==0)
        stats["Sturm roots"] += sum(V[0]-V[1] for _,d,V in counts)
        if not ok:
            u,d,V = counts[-1]
            print("FAILED",alpha,u,line(H(alpha),u),d,V,flush=True)
            extensions(alpha)
            return -1
    print("COMPLETE",N,"start",start,dict(stats),"seconds",round(monotonic()-tick,2),flush=True)
    return None
'''
path = work/"extended.py"
if path.exists():
    assert path.read_text()==source
else:
    with path.open("x") as f:
        f.write(source)
import extended as X

a = (3,2,3)
A = E.H(a)
ok,method,k,counts,p = X.certify(A)
g = E.gcd(*p)
print("EXAMPLE",a,"H",sorted(A.items()),"primitive disc in w^2 ascending",
      [v//g for v in p],"h_1 descending",E.line(A,1),"Sturm",counts,flush=True)

tick = monotonic()
for N in (13,14,15,16):
    left = 235-(monotonic()-tick)
    if left < 5 or X.exhaustive(N,budget=left) is not None:
        break
```
