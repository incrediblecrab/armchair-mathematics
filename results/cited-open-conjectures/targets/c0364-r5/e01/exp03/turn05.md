```python
from collections import Counter
from itertools import combinations, product
from math import gcd
import numpy as np

# Try to make the family-wide certificate checkable just by opposite slacks
# and residue enumeration, with no SMT, LP, or integer-kernel routine.
a,b,h,r,s,t,x,y,v = np.eye(9,dtype=int)
O = 0*a
u = 3*(a+b+2*h)-2*r-s-t
q,d,k,z = r-a-2*h,a+b+3*h-r,s-a,x-y+v
inner = (a+2*h,a+h,a,O,O)
rows = [(q,O,O),(h,q,O),(x,y,k-x-y),
        (d-x,z,t-d+x-z),(O,d-y-z,u-d+y+z)]
S = [a,b,h,q,k,r-s,s-t,t-u,u]
prior = [O,O,O]
for i,row in enumerate(rows):
    S.extend(row)
    S.extend(prior[j]-prior[j+1]-row[j+1] for j in (0,1))
    if i:
        S.extend(inner[i-1]+sum(rows[i-1][:j])-inner[i]-sum(row[:j+1])
                 for j in range(3))
    prior = [p+n for p,n in zip(prior,row)]

def prim(w):
    w = tuple(map(int,w))
    g = gcd(*w) or 1
    return tuple(c//g for c in w)

E = np.array(sorted({prim(e) for e in S if e.any()}))
A,B = -E[:,6:],E[:,:6]
res = {D:np.array(list(product(range(D),repeat=6))) for D in (2,4)}
hist, example4 = Counter(), None
for I in combinations(np.flatnonzero(A.any(axis=1)),3):
    i,j,k0 = I
    C = np.column_stack((np.cross(A[j],A[k0]),np.cross(A[k0],A[i]),np.cross(A[i],A[j])))
    det = int(A[i]@C[:,0])
    D = abs(det)
    if D < 2:
        continue
    N = (1 if det>0 else -1)*(C@B[list(I)])
    # Exactly the parameter residues that would make this vertex nonintegral.
    bad = res[D][((res[D]@N.T)%D != 0).any(axis=1)]
    V = {prim(g) for g in D*B-A@N if g.any()}
    rounds, trace = 0, []
    while len(bad):
        eq = sorted(w for w in V if w > (0,)*6 and tuple(-c for c in w) in V)
        assert eq, (I,D,len(bad))
        after = bad[((bad@np.array(eq).T)%D == 0).all(axis=1)]
        trace.append((len(bad),eq,len(after)))
        rounds += 1
        if not len(after):
            break
        # On w.p=0, the new slack is a positive multiple of the old slack.
        w = eq[0]
        j = next(j for j,c in enumerate(w) if c)
        V = {prim(w[j]*c-g[j]*d for c,d in zip(g,w)) for g in V}
        V.discard((0,)*6)
        bad = after
    hist[D,rounds] += 1
    if D == 4:
        example4 = trace
print("non-unit bases certified by (D, rounds of opposite-slack filtering):",sorted(hist.items()))
print("D=4 trace (bad residues before, forced equalities, bad residues after):",example4)
```
