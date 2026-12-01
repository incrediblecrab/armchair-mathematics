```python
from functools import cache
from math import comb, factorial
from sympy import QQ
from sympy.polys.rings import ring

R, u, y = ring("u,y", QQ)

def symbolic_gamma(r, h, q, k):
    @cache
    def gaussian(n, d):
        if not 0 <= d <= n:
            return R.zero
        if d == 0:
            return R.one
        return gaussian(n-1, d-1) + q**d * gaussian(n-1, d)

    H = {(r, "O"): [R.one]}
    for i in reversed(range(r)):
        for t in (["I"] if i == 0 else ["I", "O"] if i <= h else ["O"]):
            s = r-i
            p = [R.zero for _ in range(s)] + [(-1)**s * R.one]
            for (j, typ), v in H.items():
                if j <= i:
                    continue
                d = j-i
                if typ == "I":
                    if t == "O":
                        continue
                    n = R.one
                    if j < h:
                        for b in range(d):
                            n = n * (k-i-b)
                        n = n * QQ(1, factorial(d))
                else:
                    n = gaussian(r-i, d)
                    if t == "I":
                        n -= gaussian(r-1-i, d)
                for b, z in enumerate(v):
                    add = (-1)**(d+1) * n * z
                    for e in range(b, b+d+1):
                        p[e] = p[e] + add
            assert not p.pop()
            H[i,t] = p
    p = H[0,"I"]
    assert p == p[::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(p[i] - sum(z*comb(r-1-2*j,i-j) for j,z in enumerate(g)))
    return g

# If f(q,k) has k-degree n, substitute q=q0+u and
# k=h+L*z/(1+z), where L=kmax(q)-h. Inspect ordinary monomial
# coefficients of (1+z)^n f, also checking its z^n endpoint.
def certify(f, L):
    n = max(b for a,b in f)
    basis = [L**b * y**b * (1+y)**(n-b) for b in range(n+1)]
    p = sum(c*u**a*basis[b] for (a,b),c in f.items())
    neg = [(idx, str(c)) for idx,c in p.items() if c < 0]
    print("  degree(u,z), #positive, #negative, smallest positive,",
          "endpoint constants:",
          (max(a for a,b in p), n), len(p)-len(neg), len(neg),
          str(min(c for c in p.values() if c > 0)),
          (str(p.get((0,0),0)), str(p.get((0,n),0))))
    if neg:
        print("  first negative:", min(neg))

for r,h,q0 in [(7,2,2),(6,5,5)]:
    q = q0+u
    L = (q+1 if h == 2 else q)-h
    g = symbolic_gamma(r,h,q,h+y)
    expected = ([635040,6765531,11513106,1748256] if h == 2
                else [23242632405,28912944280,5849674040])
    assert [z.get((0,0),0) for z in g] == expected
    a,b,c = g[:3]
    if len(g) == 3:
        D = b*b-4*a*c
    else:
        d = g[3]
        D = b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d
    print("r,h,q0:", r,h,q0)
    for i,z in enumerate(g):
        print("gamma", i)
        certify(z,L)
    print("discriminant")
    certify(D,L)
```
