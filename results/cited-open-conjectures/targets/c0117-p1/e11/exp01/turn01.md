```python
from math import factorial
from fractions import Fraction

def parent(shape, j):
    a = list(shape)
    a[j] -= 1
    return tuple(x for x in a if x)

def ceildiv(a, b):
    return -((-a) // b)

dims = {(): 1}
rows = [[1]]
checks = 0
worst = (Fraction(0), None)
for s in range(1, 33):
    nxt = {}
    for mu, f in dims.items():
        for j in range(len(mu) + 1):
            if j and j < len(mu) and mu[j] == mu[j-1]:
                continue
            a = list(mu) + ([0] if j == len(mu) else [])
            a[j] += 1
            lam = tuple(a)
            nxt[lam] = nxt.get(lam, 0) + f
    p = [0] * (s + 1)
    groups = {}
    for lam, f in nxt.items():
        p[lam[0]] += f*f
        if len(lam) > 1:
            mu = parent(lam, len(lam)-1)
            total, squares = groups.get(mu, (0, 0))
            groups[mu] = total + f, squares + f*f
    for mu, (total, squares) in groups.items():
        rho = (mu[0]+1,) + mu[1:]
        assert squares <= total**2 <= (s*dims[mu])**2 <= (s*nxt[rho])**2
    assert sum(p) == factorial(s)
    for i in range(2, s+1):
        ratio = Fraction(p[i-1], s*s*p[i])
        assert ratio <= 1
        worst = max(worst, (ratio, (s, i)), key=lambda a: a[0])
        checks += 1
    rows.append(p)
    dims = nxt
print("shape inequalities, largest p(s,i-1)/(s^2 p(s,i)), location:", checks, worst)

def entry(p, i):
    return p[i] if 0 <= i < len(p) else 0

def last_bad(m, d):
    # For each possible i, minimize over both insertion endpoints.
    # Return the last feasible n>=m with a strictly negative endpoint.
    last, witness = m-1, None
    for i in range(1, m+1):
        ell = d-i
        if ell < 1:
            continue
        A, B, C = entry(rows[m-1], i), entry(rows[m-1], i-1), entry(rows[m], i)
        for slope, const, ep in [(A, B-C, "1"), (B, ell*A+(1-ell)*B-C, "n-ell+1")]:
            if slope == 0:
                assert const >= 0, (m,d,i,ep,const)
                continue
            n = ceildiv(-const, slope)-1
            if n >= max(m, ell) and n > last:
                last, witness = n, (i,ell,ep,slope*n+const)
    return last, witness

m = 11
print("m=11: degree, first permanent endpoint pass (n>=m), last-failure witness (i,ell,u,value)")
for d in range(2, 2*m+1):
    n, w = last_bad(m, d)
    print(d, n+1, w)

# At d>=2m-2 the u=1 endpoint is degree-independent.
# For A>B the other endpoint only improves with ell, so use ell=2m-2-i.
for m in range(2, 33):
    n0 = m**3
    for i in range(1, m+1):
        A, B, C = entry(rows[m-1], i), entry(rows[m-1], i-1), entry(rows[m], i)
        assert C <= (m-1)*A + m*B
        ell = max(1, 2*m-2-i)
        assert n0*A + B >= C
        if A > B:
            assert ell*A + (n0-ell+1)*B >= C
print("uniform high-degree endpoint checks passed for m=2..32")

m = 11
K = 2*m-4
J = (2*K)**(4*K*K)
target = J*(1+(K-1)**2+factorial(m))
def raw_pass(n):
    return (8*K*K-K)**n >= target*(8*(K-1)**2)**n
lo, hi = 0, 1
while not raw_pass(hi):
    hi *= 2
while hi-lo > 1:
    mid = (lo+hi)//2
    if raw_pass(mid):
        hi = mid
    else:
        lo = mid
print("m=11 exact worst-k raw moment cutoff; m^3:", hi, m**3)
```
