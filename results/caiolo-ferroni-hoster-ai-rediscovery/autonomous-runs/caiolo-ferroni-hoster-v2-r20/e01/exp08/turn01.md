```python
from math import comb, gcd
from functools import reduce
from itertools import pairwise
import sympy as sp

x = sp.Symbol("x")

def pg(q, limit):
    H, C, row = [[1]], [None, [1]], [1]
    for r in range(1, limit + 1):
        row = [1] + [row[j-1] + q**j * row[j] for j in range(1, r)] + [1]
        if r > 1:
            a = C[-1]
            C.append([u-v for u,v in zip([0]+[q**(r-1)*t for t in a], a+[0])])
        h = [0]*r
        for j in range(1, r+1):
            for i, a in enumerate(C[j]):
                w = row[j]*a
                for k, b in enumerate(H[r-j]):
                    h[i+k] += w*b
        assert h == h[::-1] and h[0] == q**comb(r, 2)
        H.append(h)
        yield r, h

def gamma(h):
    d, g = len(h)-1, []
    for i in range(d//2+1):
        g.append(h[i] - sum(a*comb(d-2*j, i-j) for j,a in enumerate(g)))
    return g

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    c = reduce(gcd, a, 0)
    return [v//c for v in a]

def sturm(a):
    a = primitive(a[:])
    if len(a) < 2:
        return 0, 0, 0
    b = primitive([i*a[i] for i in range(1,len(a))])
    chain = [a,b]
    while len(b) > 1:
        t = a[:]
        while len(t) >= len(b):
            shift = len(t)-len(b)
            c, e = abs(b[-1]), t[-1]*(1 if b[-1]>0 else -1)
            t = primitive([c*v - (e*b[i-shift] if i>=shift else 0)
                           for i,v in enumerate(t)])
        if not t:
            p = sp.Poly.from_list(chain[0][::-1], x).sqf_part()
            return sturm([int(v) for v in reversed(p.all_coeffs())])
        a,b = b,[-v for v in t]
        chain.append(b)
    def variations(vals):
        return sum((u>0)!=(v>0) for u,v in pairwise([v for v in vals if v]))
    return (len(chain[0])-1,
            variations([p[-1]*(-1)**(len(p)-1) for p in chain]),
            variations([p[0] for p in chain]))

for q, limit in [(2,40),(3,30),(4,24),(5,24),(7,22),(8,20),(9,20),
                 (11,20),(13,20),(16,20),(25,18),(32,18),(49,16),(101,16)]:
    simple = 0
    for r,h in pg(q, limit):
        g = gamma(h)
        assert all(t > 0 for t in g)
        deg, left, right = sturm(g)
        if left-right != deg:
            print("DEFICIT", "r,q =", r,q, "H ascending =",h,
                  "H square-free degree,V(-inf),V(0) =",sturm(h),
                  "gamma ascending =",g, "gamma Sturm =", (deg,left,right),flush=True)
            raise SystemExit
        simple += (deg == (r-1)//2)
        if (q,r) in {(2,7),(2,10),(3,7)}:
            print("example r,q =",r,q,"H ascending =",h,"H Sturm =",sturm(h),flush=True)
    print("q =",q,"all ranks 1 through",limit,"passed;",
          simple,"full-degree square-free gamma polynomials",flush=True)
```
