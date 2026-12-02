```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import prod

# Type (s,r,e): polar rank 2s, radical dimension r.
# e is the sign on the quotient if Q vanishes on the radical, and 0 otherwise.
def dim(A):
    s, r, e = A
    return 2*s + r

def zeros(A):
    s, r, e = A
    return (2**r * (4**s + e*2**s)) // 2

def aut(A):
    s, r, e = A
    gl = prod(2**r - 2**i for i in range(r))
    sp = 2**(s*s) * prod(4**i - 1 for i in range(1, s+1))
    if e:
        return gl * sp * 2**(2*s*r) // zeros((s, 0, e))
    return (gl // (2**r-1)) * sp * 2**(2*s*(r-1))

@cache
def hyperplanes(A):
    s, r, e = A
    h = Counter()
    # Split the defining nonzero functional according to its radical restriction.
    if e:
        if r:
            h[s, r-1, e] += (2**r-1) * 4**s
        if s:
            z = zeros((s, 0, e))
            h[s-1, r+1, e] += z-1
            h[s-1, r+1, 0] += 4**s-z
    else:
        if s:
            h[s-1, r+1, 0] += 4**s-1
        if r > 1:
            h[s, r-1, 0] += (2**r-2) * 4**s
        for sign in (-1, 1):
            h[s, r-1, sign] += zeros((s, 0, sign))
    assert sum(h.values()) == 2**dim(A)-1
    return +h

@cache
def subspaces(W):
    n = dim(W)
    layer = {W: 1}
    counts = dict(layer)
    for codim in range(1, n+1):
        nxt = Counter()
        for A, a in layer.items():
            for B, b in hyperplanes(A).items():
                nxt[B] += a*b
        divisor = 2**codim-1  # hyperplanes above a given codimension-c subspace
        assert all(v % divisor == 0 for v in nxt.values())
        layer = {B: v//divisor for B, v in nxt.items()}
        counts.update(layer)
    return counts

def delta(m, sign):
    ambient = (m, 0, sign)
    p = {A: F(1, aut(A)) for A in subspaces(ambient)}
    for W in sorted(p, key=dim, reverse=True):
        for A, n in subspaces(W).items():
            if A != W:
                p[A] -= n*p[W]
    assert min(p.values()) >= 0 and sum(p.values()) == 1
    assert sum(v for A, v in p.items() if dim(A) % 2) == F(1, 2)
    assert all((v*aut(ambient)).denominator == 1 for v in p.values())
    return sum(v*(1-F(1, zeros(A))) for A, v in p.items())

def times_linear(poly, a, b):
    return [a*v+b*w for v, w in zip(poly+[0], [0]+poly)]

# Derive raw moments from frame-extension moments, not from the proposed answers.
mom = [1]
poly = [1]
for j in range(1, 13):
    poly = times_linear(poly, -2**(j-1), 1)
    mom.append(2**(j*(j+1)//2) - sum(c*v for c, v in zip(poly, mom)))

def EL(t):
    poly = [1]
    for i in range(1, t+1):
        poly = times_linear(poly, 4**i, -1)
    return F(sum(c*v for c, v in zip(poly, mom)),
             prod(4**i-1 for i in range(1, t+1)))

@cache
def weight(d):
    ans = F(0)
    for s in range(d//2+1):
        r = d-2*s
        for e in (1, -1, 0):
            if (e == -1 and not s) or (not e and not r):
                continue
            A = (s, r, e)
            ans += (1-F(1, zeros(A)))/aut(A)
    return ans

for d in (1, 2, 3):
    monomials = [(1<<i) | (1<<j) for i in range(d) for j in range(i, d)]
    evaluations = [sum(1<<k for k, u in enumerate(monomials) if x & u == u)
                   for x in range(2**d)]
    hist = Counter(sum((a & x).bit_count() % 2 == 0 for x in evaluations)
                   for a in range(2**len(monomials)))
    gl = prod(2**d-2**i for i in range(d))
    assert weight(d) == sum(n*(1-F(1,z)) for z,n in hist.items()) / gl
    print("dimension, zero-count histogram, weight:", d, sorted(hist.items()), weight(d))

print("moments:", mom[:4], "E L1, E L3:", EL(1), EL(3))
bound = (EL(3)*(weight(1)+weight(2)) + EL(1)*weight(3))/2
print("uniform m>=6:", bound, "excess over 3/10:", bound-F(3,10))

# For all m>=M, d+t<M guarantees stable extension moments through odd degree t.
def parity_bound(M):
    ans = F(0)
    for d in range(1, M-1):
        t = M-1-d
        t -= (t % 2 == 0)
        ans += EL(t)*weight(d)/2
    return ans

rows = {}
for m in range(3, 13):
    for sign in (1, -1):
        rows[m, sign] = delta(m, sign)
    print("rank, exact delta(+), exact delta(-):", m, rows[m,1], rows[m,-1])
    if m >= 5:
        b = parity_bound(m+1)
        if b > min(rows.values()):
            print("uniform bound for ranks >=", m+1, ":", b)
            print("sharp family minimum:", min(rows.values()),
                  "attained at", [k for k,v in rows.items() if v == min(rows.values())])
            break
```
