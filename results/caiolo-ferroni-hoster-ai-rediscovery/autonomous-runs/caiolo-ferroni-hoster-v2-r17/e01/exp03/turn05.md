```python
from collections import Counter
from itertools import accumulate
import sympy as sp

# For q=2 and n<=2, specialize t to w in F4, w^2=w+1.
# One irrational line point belongs to a rational span iff the whole
# marked line does; any two distinct added points span that line.
# Thus this specialization preserves the rank of every subset.
def actual_flats(n):
    r = 5
    mask = (1 << r) - 1
    # a+(b*w) encoded as a | (b<<r), with binary coordinate vectors a,b.
    def times_w(v):
        a,b = v & mask, v >> r
        return b | ((a ^ b) << r)
    pts = list(range(1, mask+1)) + [1 | (2<<r), 3 | (2<<r)][:n]
    current = {frozenset([0])}
    flats = []
    for k in range(r+1):
        next_spaces = set()
        for W in current:
            F = sum(1<<j for j,v in enumerate(pts) if v in W)
            flats.append((k,F))
            seen = set(W)
            for v in pts:
                if v in seen:
                    continue
                u = times_w(v)
                V = W.union((w^v for w in W), (w^u for w in W),
                            (w^v^u for w in W))
                assert len(V) == 4**(k+1)
                # All points in this span but outside W give the same extension.
                seen.update(V)
                next_spaces.add(V)
        current = next_spaces
    assert len({f for _,f in flats}) == len(flats)
    return flats

def from_definitions(flats):
    mu, H = [], []
    for i,(k,F) in enumerate(flats):
        # rev[lo] collects mu(lo,w) x^(rk(w)-rk(lo)) for w<F.
        rev = {}
        for j in range(i):
            l,W = flats[j]
            if W & F != W:
                continue
            for lo,v in mu[j].items():
                a = rev.setdefault(lo, [0]*(k-flats[lo][0]+1))
                a[l-flats[lo][0]] += v
        m = {i:1}
        h = [0]*max(k,1)
        if k == 0:
            h[0] = 1
        for lo,a in rev.items():
            d = len(a)-1
            a[-1] = m[lo] = -sum(a)
            # Strict entry of the sign-twisted reverse kernel divided by x-1.
            bar = [(-1)**(d+1)*v for v in accumulate(a[:-1])]
            assert sum(a) == 0
            for j,u in enumerate(bar):
                for t,v in enumerate(H[lo]):
                    h[j+t] += u*v
        mu.append(m)
        H.append(h)
    return H[-1], mu[-1][0]

for n in (0,1,2):
    flats = actual_flats(n)
    h, mob = from_definitions(flats)
    a,b,c = 1024+512*n, 7968+5184*n, 14788+10232*n
    assert h == [a,b,c,b,a] and mob == -a
    print("q=2 n=",n,"flats by rank:",sorted(Counter(k for k,_ in flats).items()),
          "mu:",mob,"H*:",h,"discriminant:",b*b-4*a*(c-2*a))

# Compact all-q rank-five certificate: exhibit one common negative
# evaluation for the undeformed gamma polynomial and its increment.
q = sp.Symbol("q")
p = [q**10, q**4*(3*q**5+5*q**4+5*q**3+5*q**2+2*q+2),
     q**2*(q+1)**2*(q**2+1)**2]
s = [q**9, q**3*(q**2+q+1)*(3*q**4+q**3-q+2),
     q**3*(q+1)*(2*q**4+q**2+1)]
for name,row in (("base",p),("increment",s)):
    v = sp.Poly(sp.cancel(-sum(c*(-q)**i for i,c in enumerate(row))/q**4),q)
    assert min(v.shift(2).all_coeffs())>0
    print(name,"-gamma(-q)/q^4 =",v.as_expr(),"; at q=2+u coefficients ascending:",
          v.shift(2).all_coeffs()[::-1])
```
