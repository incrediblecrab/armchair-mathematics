```python
from collections import Counter
from functools import cache, reduce
from math import comb, factorial, gcd
import numpy as np
import sympy as sp

A, B, C, D = 3, 12, 48, 192
excluded = {A|B, A|C, A|D, B|C, B|D}
bases = [s for s in range(256) if s.bit_count() == 4 and s not in excluded]
rk = [max((s & b).bit_count() for b in bases) for s in range(256)]
flats = sorted((s for s in range(256)
                if all(rk[s | (1 << j)] > rk[s] for j in range(8) if not s >> j & 1)),
               key=lambda s: (rk[s], s))
assert len(flats) == 79
mu, profile = {}, {}
typ = lambda f: (rk[f], f.bit_count())
for f in flats:
    lower = [g for g in flats if g & f == g]
    counts = Counter()
    for g in lower:
        mu[g,f] = 1 if g == f else -sum(mu[g,j] for j in lower if j != f and j & g == g)
        assert (-1)**(rk[f]-rk[g]) * mu[g,f] > 0
        counts[typ(g)] += abs(mu[g,f])
    data = (abs(mu[0,f]), counts)
    assert profile.setdefault(typ(f), data) == data
print("flats by rank:", sorted(Counter(map(lambda f: rk[f], flats)).items()),
      "mu(bottom,top):", mu[0,255])

gauss, h = {}, {}
for a in range(10):
    for i in range(a+1):
        p = np.zeros(i*(a-i)+1, dtype=object)
        if i in (0,a):
            p[0] = 1
        else:
            v, w = gauss[a-1,i-1], gauss[a-1,i]
            p[:len(v)] += v
            p[i:i+len(w)] += w
        gauss[a,i] = p
    for f, (m0, counts) in sorted(profile.items()):
        H = np.zeros((max(1,a+f[0]), comb(a,2)+1), dtype=object)
        H[0,0] = m0
        for i in range(a+1):
            for g, m in counts.items():
                d = a-i+f[0]-g[0]
                if d < 2:
                    continue
                v = np.array([np.convolve(row, gauss[a,i]) for row in h[i,g]],
                             dtype=object) * m
                height, width = v.shape
                for j in range(1,d):
                    H[j:j+height,:width] += v
        h[a,f] = H

H = h[9,typ(255)]
assert H.shape == (13,37) and np.array_equal(H, H[::-1])
res = H.copy()
R = []  # descending in t, ascending in u
for j in range(7):
    p = res[j].copy()
    R.append(list(map(int,p)))
    for i in range(13-2*j):
        res[i+j] -= comb(12-2*j,i)*p
assert not res.any()
assert R[0] == [30]+[0]*36

def trim(p):
    p = list(p)
    while len(p)>1 and p[-1]==0:
        p.pop()
    return p

def ev(p,z):
    v = 0
    for c in reversed(p):
        v = v*z+c
    return v

def variations(p):
    nz = [c > 0 for c in p if c]
    return sum(a != b for a,b in zip(nz,nz[1:]))

def interval_transform(p):
    # (v+2)^deg(p) p(1/(v+2)); v >= 0 corresponds to 0 < u <= 1/2.
    p = trim(p)
    q = [p[0]]
    for c in p[1:]:
        q = [2*q[0]+c] + [a+2*b for a,b in zip(q,q[1:])] + [q[-1]]
    return trim(q)

t = sp.symbols("t")
R0 = sp.Poly.from_list([p[0] for p in R], t)
Rhalf = sp.Poly.from_list([sum(c << (36-i) for i,c in enumerate(p)) for p in R],t)
print("R_0:", sp.factor(R0.as_expr()))
print("2^36 R_(1/2), descending:", Rhalf.all_coeffs())
print("endpoint root isolators:", Rhalf.intervals())
print("R coefficient checks (u-degree, lowest u-power, interval variations, sign at 1/2):",
      [(len(trim(p))-1,next(i for i,c in enumerate(p) if c),
        variations(interval_transform(p)),int(sp.sign(interval_transform(p)[0]))) for p in R])

# In descending monomial order the leading s-by-s Bezout determinant of R,R'
# equals lc(R)^(2s) times the leading Newton-sum Hermite determinant:
# the Bezoutian is the sum over roots z of [R(t)/(t-z)] [R(y)/(y-z)].
# Recover the determinant polynomials by one integer evaluation. Each Bezout
# entry has coefficient l1 norm <= 36 W^2, so the signed digits are unique.
W = sum(abs(c) for p in R for c in p)
bound = factorial(6)*(36*W**2)**6
bits = (2*bound+1).bit_length()
base = 1 << bits
f = [ev(p,base) for p in R[::-1]]
g = [(j+1)*f[j+1] for j in range(6)] + [0]
M = [[0]*6 for _ in range(6)]
for i in range(1,7):
    for j in range(i):
        w = f[i]*g[j]-f[j]*g[i]
        for b in range(i-j):
            M[5-(i-1-b)][5-(j+b)] += w

@cache
def det(cols):
    r = len(cols)-1
    if r < 0:
        return 1
    return sum((-1)**(r+j)*M[r][c]*det(cols[:j]+cols[j+1:])
               for j,c in enumerate(cols))

def unpack(n):
    p = []
    while n:
        c = n & (base-1)
        if c > base//2:
            c -= base
        assert abs(c) <= bound
        p.append(c)
        n = (n-c) >> bits
    return p or [0]

print("Leading Hermite minors (positive rescaling):")
for s in range(1,7):
    p = unpack(det(tuple(range(s))))
    assert len(p)-1 <= 72*s
    content = reduce(gcd,p,0)
    p = [c//content for c in p] if content else p
    q = interval_transform(p)
    print("s, degree, order at 0, first nonzero primitive coefficient,",
          "interval variations, sign at 1/2 =",
          s,len(p)-1,next((i for i,c in enumerate(p) if c),None),
          next((c for c in p if c),0),variations(q),int(sp.sign(q[0])), flush=True)
    if variations(q):
        print("coefficient sign variations before interval transform:",variations(p))
```
