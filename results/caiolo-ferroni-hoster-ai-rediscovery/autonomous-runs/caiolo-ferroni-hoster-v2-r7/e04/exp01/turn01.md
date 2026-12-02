```python
from functools import cache
from fractions import Fraction
from math import comb, factorial

@cache
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

@cache
def gamma(q, m):
    # From the defining kernel: A H* = B, where on a rank gap e,
    # A_e = (-1)^e (1 + ... + x^e), B_e = (-x)^e.
    h = {}
    for rank in range(4, -1, -1):
        d = 5-rank
        for k in range(min(rank, m)+1):
            i = rank-k
            p = [-(-1)**d] * d  # B_d - A_d h(top), with h(top)=1
            for e in range(1, d):
                for v in range(min(e, m-k)+1):
                    u = e-v
                    count = gaussian(5-i, u, q) * comb(m-k, v)
                    upper = h[i+u, k+v]
                    for j, z in enumerate(upper):
                        for l in range(e+1):
                            p[j+l] -= (-1)**e * count * z
            assert p == p[::-1]
            h[i,k] = p
    a, h1, h2, _, _ = h[0,0]
    b = h1-4*a
    return a, b, h2-6*a-2*b

def differences(v):
    row = []
    while v:
        row.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return row

# Every flag count has degree <=4 in m (at most four new points in
# its largest proper flat) and <=10 in q (the old flag refines to
# a full flag in dimension five). Hence these differences recover
# complete polynomials, not just signs at a finite grid of parameters.
def certificate(stat, nq, nm):
    by_q = [differences([stat(*gamma(q,m)) for m in range(nm+1)])
            for q in range(2, 2+nq+1)]
    return [differences([row[k] for row in by_q]) for k in range(nm+1)]

def leading(row):
    d = max(j for j,z in enumerate(row) if z)
    return d, str(Fraction(row[d], factorial(d)))

abc = [certificate(lambda *v: v[s], 10, 4) for s in range(3)]
print("Leading (q-degree, coefficient) in each binom(m,k) row, for a,b,c:")
for k in range(5):
    print(k, [leading(C[k]) for C in abc])

for name, stat, nq, nm in [
    ("a", lambda a,b,c:a, 10,4),
    ("b", lambda a,b,c:b, 10,4),
    ("c", lambda a,b,c:c, 10,4),
    ("b^2-4ac", lambda a,b,c:b*b-4*a*c, 20,8),
    ("b^2-9ac", lambda a,b,c:b*b-9*a*c, 20,8),
]:
    rows = certificate(stat,nq,nm)
    # Independent off-grid check on the recovered bivariate identity.
    for q,m in [(29,17),(64,6*64**2),(101,15*101**3//7)]:
        reconstructed = sum(z*comb(q-2,j)*comb(m,k)
                            for k,row in enumerate(rows) for j,z in enumerate(row))
        assert reconstructed == stat(*gamma(q,m))
    neg = [(k,j,z) for k,row in enumerate(rows) for j,z in enumerate(row) if z<0]
    print(name, "constant =",rows[0][0], "negative coefficient count =",len(neg),
          "first negative =",neg[:1])
    if name == "b^2-9ac":
        print("rows k=0..8, (constant at q=2, highest nonzero q-difference index, smallest nonzero difference):")
        print([(r[0], max(j for j,z in enumerate(r) if z), min(z for z in r if z)) for r in rows])

for q,m in [(2,0),(2,1),(2,17),(3,54),(7,735)]:
    a,b,c = gamma(q,m)
    print("q,m =", (q,m), "gamma =", (a,b,c), "R =", Fraction(b*b,4*a*c))
```
