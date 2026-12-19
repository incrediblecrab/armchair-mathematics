```python
from fractions import Fraction as Q
from math import comb, isqrt
from itertools import product
from collections import Counter
from importlib.util import find_spec
from shutil import which
from ctypes.util import find_library
import sympy as sp

def kernel(n, parity):
    h = (n + 1) // 2
    r = [n - 2*k for k in range(h)]
    w = [(-1)**k * comb(n, k) * r[k]**parity for k in range(h)]
    v = [x*t*t for x, t in zip(w, r)]
    B = []
    for k in range(2, h):
        x1, rem = divmod(-w[k]*(r[k]**2-r[0]**2), w[1]*(r[1]**2-r[0]**2))
        assert rem == 0
        x0, rem = divmod(-w[k]-w[1]*x1, w[0])
        assert rem == 0
        x = [x0, x1] + [int(i == k) for i in range(2, h)]
        assert sum(a*b for a,b in zip(w,x)) == sum(a*b for a,b in zip(v,x)) == 0
        B.append(x)
    # The free-coordinate block is the identity, so this is the full integer kernel.
    return w, v, B

def enumerate_ball(B, radius2):
    d, h = len(B), len(B[0])
    orth, mu, norm = [], [], []
    for b in B:
        s = list(map(Q, b))
        row = []
        for u, t in zip(orth, norm):
            m = sum(x*y for x,y in zip(b,u)) / t
            s = [x-m*y for x,y in zip(s,u)]
            row.append(m)
        orth.append(s)
        mu.append(row)
        norm.append(sum(x*x for x in s))
    z = [0]*d
    def visit(i, budget):
        if i < 0:
            x = tuple(sum(z[j]*B[j][k] for j in range(d)) for k in range(h))
            assert sum(t*t for t in x) <= radius2
            yield x
            return
        shift = sum((z[j]*mu[j][i] for j in range(i+1,d)), Q(0))
        p, q = shift.as_integer_ratio()
        bound = budget*q*q / norm[i]
        D = isqrt(bound.numerator // bound.denominator)
        for t in range(-((D+p)//q), (D-p)//q + 1):
            z[i] = t
            yield from visit(i-1, budget - norm[i]*(t+shift)**2)
    yield from visit(d-1, Q(radius2))

n = 15
h = (n+1)//2
sides = {}
for parity, side in [(1,"a"), (0,"b")]:
    w,v,B = kernel(n,parity)
    R = [list(map(int,row)) for row in sp.Matrix(B).lll().tolist()]
    ball = list(enumerate_ball(R,h))
    T = {x for x in ball if max(map(abs,x)) <= 1}
    direct = {x for x in product((-1,0,1), repeat=h)
              if sum(a*b for a,b in zip(x,w)) == 0 and sum(a*b for a,b in zip(x,v)) == 0}
    assert T == direct and len(set(ball)) == len(ball)
    sides[side] = T
    print(side, "rank", len(B), "ball", len(ball), "ternary", len(T),
          "ternary_by_weight", sorted(Counter(sum(t*t for t in x) for x in T).items()))

matched = set()
for a in sides["a"]:
    for b in sides["b"]:
        if all(bool(x) != bool(y) for x,y in zip(a,b)):
            g = [x+y for x,y in zip(a,b)] + [x-y for x,y in reversed(list(zip(a,b)))]
            assert set(g) <= {-1,1}
            mask = sum((t == 1) << k for k,t in enumerate(g))
            assert mask not in matched
            matched.add(mask)

brute = set()
hist = Counter()
for mask in range(1 << (n+1)):
    f = [(mask >> k) & 1 for k in range(n+1)]
    degree = -1
    for j in range(n+1):
        if f[0]:
            degree = j
        f = [y-x for x,y in zip(f,f[1:])]
    if degree <= n-4:
        brute.add(mask)
    if mask not in (0, (1 << (n+1))-1):
        hist[n-degree] += 1
assert brute == matched
print("n", n, "matched_profile_masks", sorted(matched), "nonconstant_deficit_histogram", sorted(hist.items()))
for mask in sorted(matched - {0, (1 << (n+1))-1}):
    S = [k for k in range(n+1) if mask >> k & 1]
    moments = [sum((-1)**k*comb(n,k)*k**j for k in S) for j in range(4)]
    degree = max(j for j in range(n+1) if sum((-1)**(j-k)*comb(j,k) for k in S if k<=j))
    print("CANDIDATE", n, S, moments, degree)

print("larger-rank backends:",
      {p:bool(find_spec(p)) for p in ("flint","fpylll","cypari2","gmpy2","numba")},
      {p:which(p) for p in ("fplll","flatter","gp","g++")},
      {p:find_library(p) for p in ("flint","fplll","pari","gmp")})
```
