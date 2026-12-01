```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import sympy as sp

def chow_table(q, C, A, B):
    @cache
    def gauss(n, k):
        if k == 0 or k == n:
            return 1
        return gauss(n-1, k-1) + q**k * gauss(n-1, k)

    def D(k, i, j):
        return k*(k-1)//2 + i*(i-1)//2 + j*(j-1)//2 + k*(i+j)

    bottom = (0, 0, 0)
    aug, results = {bottom: [1]}, {}
    for t in product(range(C+1), range(A+1), range(B+1)):
        k, i, j = t
        if i+j == 0:
            continue
        r = sum(t)
        bands = [[0]*(r-d+1) for d in range(r+1)]
        mob_check = (-1)**(r+1)  # top's contribution to |mu(bottom,top)|
        for u in product(range(k+1), range(i+1), range(j+1)):
            l, p, s = u
            if u == t or (p+s == 0 and u != bottom):
                continue
            d = r-sum(u)
            n = gauss(k,l)*gauss(i,p)*gauss(j,s)*q**((k-l)*(p+s))
            w = (-1)**(d+1)*n
            for z, v in enumerate(aug[u]):
                bands[d][z] += w*v
            if u != bottom:
                mob_check += (-1)**(sum(u)+1)*n*q**D(k-l,i-p,j-s)
        # 4.6 uses shifts 0,...,d; 4.7 cancels precisely shift d for H*.
        f, h = [0]*(r+1), [0]*r
        for d in range(1,r+1):
            for z, v in enumerate(bands[d]):
                for e in range(d):
                    h[z+e] += v
                f[z+d] += v
        for z, v in enumerate(h):
            f[z] += v
        assert h == h[::-1] and f == f[::-1] and h[0] == mob_check
        aug[t] = f
        residual, g = h[:], []
        for m in range((r-1)//2+1):
            v = residual[m]
            g.append(v)
            for e in range(r-2*m):
                residual[m+e] -= v*comb(r-1-2*m,e)
        assert not any(residual)
        results[t] = (h,g)
    return results

x, Q = sp.symbols("x Q")
def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    G = sp.Poly.from_list(g[::-1],x,domain=sp.ZZ)
    P = G.sqf_part()
    f = P.primitive()[1]
    h = f.diff().primitive()[1]
    seq = [f,h]
    while h.degree() > 0:
        # Positive divisor LC makes pseudo-division a positive rescaling.
        v = -f.prem(h if h.LC() > 0 else -h)
        assert not v.is_zero
        f,h = h,v.primitive()[1]
        seq.append(h)
    left = variations([int(sp.sign(v.LC()))*(-1)**v.degree() for v in seq])
    right = variations([int(sp.sign(v.TC())) for v in seq])
    return G.degree(),P.degree(),left,right

for q in (2,3,5,8,16,64):
    hist = Counter()
    for (c,a,b),(h,g) in chow_table(q,3,6,6).items():
        if not (c and 1 <= a <= b and c+a+b >= 5):
            continue
        assert min(g) > 0
        deg,sq,v0,v1 = sturm(g)
        hist[(deg,sq,v0,v1)] += 1
        if v0-v1 != sq:
            print("COUNTEREXAMPLE", (c,a,b),q,"H* ascending",h,"G ascending",g,
                  "degree,squarefree degree,V(-inf),V(0)",(deg,sq,v0,v1),flush=True)
        if q == 2 and (c,a,b) == (3,1,1):
            print("example",(c,a,b),q,h,g,(deg,sq,v0,v1))
    print("q",q,"cases",sum(hist.values()),"Sturm histogram",sorted(hist.items()),flush=True)

# A parametric certificate for the largest allowed common dimension in rank 5.
_,g = chow_table(sp.Poly(Q,Q,domain=sp.ZZ),3,1,1)[3,1,1]
g = [sp.sympify(v.as_expr() if isinstance(v,sp.Poly) else v) for v in g]
disc = sp.expand(g[1]**2-4*g[0]*g[2])
print("symbolic (3,1,1), G ascending:",[sp.factor(v) for v in g])
print("quadratic discriminant:",sp.factor(disc))
for name,p in zip(("constant","linear","leading","discriminant"),g+[disc]):
    shifted = sp.Poly(p,Q).shift(2)
    print(name,"at Q=2",shifted.TC(),"degree",shifted.degree(),
          "min coefficient in Q-2 basis",min(shifted.all_coeffs()))
```
