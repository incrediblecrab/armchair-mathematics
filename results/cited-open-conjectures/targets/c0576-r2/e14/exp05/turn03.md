```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import factorial, prod
from pathlib import Path
import tempfile
import numpy as np

p = Path("fano_line167_njbet_0p.npz")
with np.load(p) as f:
    rows = f["rows"].astype(np.int64)
    F, r, T, H = (f[k].tolist() for k in ("F","r","T","H"))
sub = lambda x,y: x & y == x
E = 255
S = sorted([3,12]+T+H+[31,158,E],key=lambda x:(r[x],x))
z = {g:rows[:,0]*int(sub(3,g))+rows[:,1]*int(sub(12,g)) for g in F}
for j,g in enumerate(T+H,2):
    z[g] = rows[:,j]
for g,val in ((31,5),(158,5),(E,8)):
    z[g] = np.full(len(rows),val,dtype=np.int64)
# Simplicial classes h_f = alpha - sum_{g proper, g >= f} x_g.
t = {}
for g in S:
    t[g] = z[g]-sum(t[f] for f in t if sub(f,g))
for g in F:
    assert np.all(z[g]==sum(t[f] for f in S if sub(f,g)))
assert all(np.all(z[g]>=z[f]) for g in F for f in F if sub(f,g))

# LLPP: chi(product eta_f) is the dragon-Hall indicator,
# eta_f = 1 - [L_{h_f}^{-1}]. Top-degree mixed intersections
# have the same indicator. Test every submultiset, including repeats.
def admissible(fs):
    for k in range(1,len(fs)+1):
        for q in combinations(fs,k):
            g=0
            for f in q:
                g |= f
            if r[g]<=k:
                return False
    return True

B,P = {},{}
for f in S:
    b = power = np.ones(len(rows),dtype=np.int64)
    for j in range(1,5):
        b = b*(t[f]-j+1)//j
        power = power*t[f]
        B[f,j],P[f,j] = b,power
Q = np.ones(len(rows),dtype=np.int64)
V = np.zeros_like(Q)
counts=[]
for k in range(1,5):
    n=0
    for fs in combinations_with_replacement(S,k):
        if not admissible(fs):
            continue
        n+=1
        m=Counter(fs)
        Q += (-1)**k * prod(B[f,j] for f,j in m.items())
        if k==4:
            V += (24//prod(factorial(j) for j in m.values())) * prod(P[f,j] for f,j in m.items())
    counts.append(n)
print("simplicial support",S,"admissible multiset counts (degrees 1..4)",counts)
print("gap-two survivors by (sign V,sign Q)",sorted(Counter(zip(np.sign(V).tolist(),np.sign(Q).tolist())).items()))
for u in (1,2,3):
    for v in (1,2,3):
        sel=(rows[:,0]==u)&(rows[:,1]==v)&(V>0)
        if sel.any():
            print((u,v),"positive volumes",int(sel.sum()),"Qmin",int(Q[sel].min()),
                  "negative Q",int((sel&(Q<0)).sum()))
for i in sorted(np.flatnonzero((V>0)&(Q<0)),key=lambda i:(Q[i],-V[i]))[:5]:
    print("unverified",rows[i].tolist(),"V,Q",int(V[i]),int(Q[i]))
with tempfile.NamedTemporaryFile(dir=".",prefix="fano167_scores_",suffix=".npz",delete=False) as out:
    np.savez_compressed(out,V=V,Q=Q)
    print("saved",Path(out.name).name)
```
