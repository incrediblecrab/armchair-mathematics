```python
from functools import cache
from itertools import product
from collections import Counter
from fractions import Fraction
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

K, u = ring("u", ZZ)
q = u + 2
zero, one = K.zero, K.one

@cache
def gb(n,k):
    return one if k in (0,n) else gb(n-1,k-1) + q**k*gb(n-1,k)

@cache
def fh(c,a,b,R):
    if R == 0:
        return (one,), (one,)
    rows = [[zero]*(r+1) for r in range(R)]
    for i,j,k in product(range(c+1),range(a+1),range(b+1)):
        r = i+j+k
        if r < R:
            mult = gb(c,i)*gb(a,j)*gb(b,k)*q**((c-i)*(j+k))
            for e,v in enumerate(fh(i,min(j,k),max(j,k),r)[0]):
                rows[r][e] = rows[r][e] + mult*v
    F, H = [zero]*(R+1), [zero]*R
    for r,row in enumerate(rows):
        for e,v in enumerate(row):
            d = R-r
            term = v if d%2 else -v
            for z in range(e,e+d):
                H[z] = H[z]+term
                F[z] = F[z]+term
            F[e+d] = F[e+d]+term
    return tuple(F),tuple(H)

def positive(p):
    return p.get((0,),0)>0 and all(v>=0 for v in p.values())

def node_sign(g,k):
    # (-1)^k g[k]^d G(-2*g[k-1]/g[k])
    num, den = -2*g[k-1], g[k]
    p, scale = g[-1], one
    for v in reversed(g[:-1]):
        scale = scale*den
        p = p*num + v*scale
    return -p if k%2 else p

counts = Counter()
failed_kurtz, failed_nodes = [], []
min_ratio, witness = None, None
for c,a,b in product(range(1,4),range(1,6),range(1,6)):
    if a>b:
        continue
    for R in range(max(5,c+a+b-2),c+a+b+1):
        H = fh(c,a,b,R)[1]
        d = (R-1)//2
        g = []
        for k in range(d+1):
            g.append(H[k] - sum((v*comb(R-1-2*j,k-j)
                                 for j,v in enumerate(g)),zero))
        assert all(positive(p) for p in g)
        kurtz, nodes = True, True
        for k in range(1,d):
            A, B = g[k]**2, g[k-1]*g[k+1]
            r, i = min((Fraction(int(A.get(i,0)),int(v)),i[0])
                       for i,v in B.items() if v>0)
            if min_ratio is None or r<min_ratio:
                min_ratio, witness = r,(c,a,b,R,k,i)
            strong = positive(A-4*B)
            # If the simple quadratic inequality fails, test actual separator signs.
            if not strong:
                failed_kurtz.append((c,a,b,R,k))
                kurtz = False
        if not kurtz:
            for k in range(1,d):
                if not positive(node_sign(g,k)):
                    nodes = False
                    failed_nodes.append((c,a,b,R,k,"sign"))
                if k+1<d and not positive(g[k]**2-g[k-1]*g[k+1]):
                    nodes = False
                    failed_nodes.append((c,a,b,R,k,"order"))
        counts["cases"] += 1
        counts["quadratic inequalities tested"] += d-1
        counts["Kurtz cases"] += int(kurtz)
        counts["extra cases certified by separators"] += int(not kurtz and nodes)
        if (c,a,b,R)==(1,1,5,5):
            print("twice-truncated example at q=2: H ascending",
                  [int(p[(0,)]) for p in H],"G ascending",[int(p[(0,)]) for p in g],
                  "g1^2-4g0g2",int((g[1]**2-4*g[0]*g[2])[(0,)]))
print(dict(counts))
print("uniform coefficient-ratio lower bound",min_ratio,
      "at (c,a,b,R,k,power of q-2)",witness)
print("uncertified quadratic inequalities",len(failed_kurtz),failed_kurtz[:12])
print("uncertified separator tests",len(failed_nodes),failed_nodes[:12])
```
