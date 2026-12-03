```python
from itertools import product
from collections import defaultdict
from functools import lru_cache
from sympy import ZZ
from sympy.polys.rings import ring

R,A,u,v,w,z = ring("A,u,v,w,z", ZZ)

def fall(x, k):
    out = R.one
    for i in range(k):
        out *= x-i
    return out

# Put x=af/c, y=b/c, t=cf/d, h=e/f. Then P=cd*S, with
# S=x+(1+y)*(1+t+t*h). At the requested exponents read
# [x^A y^(B+2) t^k h^E] S^m times J^2, 4*J*K, K^2, where
# J=(x+1+y)*(x+y*(1+t+t*h)), K=(x+(1+y)*(1+t*h))*1.
# View each of these as four restricted factors among N=m+4 copies of S.
# Four slot colors: x, bare, t*h, t. A y-mark is independent of the
# non-x color, with exactly B+2 marks among the N-A non-x slots.
def rows(j, E, G, B):
    n = j+E+G
    colors = (A,j+4,E,G)
    result = []
    for p in (2,1,0):  # p copies of J; 2-p copies of K
        s = 2-p
        masks = [(0,1)]*p + [(0,1,2,3)]*p + [(0,1,2)]*s + [(1,)]*s
        H = R.zero
        for seq in product(*masks):
            l = sum(t != 0 for t in seq[p:2*p])
            term = fall(B+2,l)*fall(n-B+2,s)*fall(n+4-l-s,2-l-s)
            for i, count in enumerate(colors):
                term *= fall(count,seq.count(i))
            H += term
        result.append(H)
    return result  # common positive normalization; 4 not included in middle

@lru_cache(None)
def stirling(n,k):
    if n == 0:
        return int(k == 0)
    if k <= 0 or k > n:
        return 0
    return k*stirling(n-1,k)+stirling(n-1,k-1)

def falling_basis(poly):
    terms = dict(poly)
    for i in range(5):
        nxt = defaultdict(int)
        for ex,c in terms.items():
            for k in range(ex[i]+1):
                s = stirling(ex[i],k)
                if s:
                    nxt[ex[:i]+(k,)+ex[i+1:]] += c*s
        terms = {ex:c for ex,c in nxt.items() if c}
    return terms

# Split 0 <= B <= j+E+G at j and j+E. The five ring variables
# are independent nonnegative integers on each of the three cones.
for name,par in [
    ("B<=j", (u+v,w,z,u)),
    ("j<=B<=j+E", (u,v+w,z,u+v)),
    ("j+E<=B", (u,v,w+z,u+v+w))
]:
    h0,h1,h2 = rows(*par)
    sq,ends = h1*h1, h0*h2
    for bound in (16,1):
        poly = 16*sq-bound*ends
        fb = falling_basis(poly)
        neg = [(ex,c) for ex,c in fb.items() if c<0]
        print(name, "bound",bound, "ordinary negatives",sum(c<0 for c in poly.values()),
              "falling nonzero", len(fb), "falling negatives",len(neg),
              "min coeff",min(fb.values()), "constant",fb.get((0,)*5,0),
              "first negative", neg[:1], flush=True)
```
