```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt
from time import monotonic
import numpy as np

# First extract a small, independently checkable p=47 certificate.
# For chord gaps k,r, L_k/L_r <= k*t/d[r] by the sine bounds
# sin(x)<=x, sin(x)>=x-x^3/6 and pi^2<10.
p = 47
A = sorted({x*x % p for x in range(p)})
C = [[] for _ in range(p)]
for i, j in combinations(A, 2):
    C[(i+j) % p].append((i, j, min(j-i, p-j+i)))
t = 3*p*p
d = [r*(t-5*r*r) for r in range(p//2+1)]

def options(w):
    out = {i: [] for i in A}
    for group in C:
        for i, j, k in group:
            bound = max(Fraction(k*t*(w[v]+w[z]), d[r])
                        for v, z, r in group if (v,z) != (i,j))
            out[i].append((bound, j))
            out[j].append((bound, i))
    return out

w = dict.fromkeys(A, 1)
for step in range(25):
    opt = options(w)
    new = {i: int(min(opt[i])[0]) + 1 for i in A}
    if new == w:
        # If i maximizes h_i/w_i, its witness chord has strictly
        # larger sum-slope than every competitor in that chord class.
        eligible = {}
        for i in A:
            for bound, j in opt[i]:
                if bound < w[i]:
                    eligible.setdefault(tuple(sorted((i,j))), {})[i] = bound/w[i]
        left, cover = set(A), []
        while left:
            e = min((e for e in eligible if left.intersection(eligible[e])),
                    key=lambda e: (-len(left.intersection(eligible[e])),
                                   max(eligible[e][i] for i in left.intersection(eligible[e])), e))
            covered = sorted(left.intersection(eligible[e]))
            cover.append((e, covered, max(eligible[e][i] for i in covered)))
            left.difference_update(covered)
        print("47 weights differing from 1:", {i:x for i,x in w.items() if x != 1})
        print("witness edges, anchors certified, upper ratios:", cover)
        print("worst competitor bound:", max(b for _,_,b in cover), flush=True)
        break
    assert all(new[i] >= w[i] for i in A)
    w = new
else:
    print("no small integer certificate; using two-round certificate", flush=True)

b = dict.fromkeys(A, 10000)
for step in (1, 2):
    opt = options(b)
    b = {i:min(b[i], -(-min(opt[i])[0].numerator//min(opt[i])[0].denominator)) for i in A}
    print("47 round", step, "max bound", max(b.values()),
          "where attained", [i for i in A if b[i] == max(b.values())], flush=True)

# Extend the same strict-maximum test. Inspect gaps <=32 explicitly;
# every omitted chord has length >= L_(K+1) and height sum <=2H.
# Only integer arithmetic; a time cutoff never counts an untested prime.
def bounded_screen(p):
    H, t = 10**6, 3*p*p
    K = min(32, p//2)
    k = np.arange(1, K+1, dtype=np.int64)
    row = np.arange(p)
    I = ((row[:,None]-k)*((p+1)//2)) % p
    J = (I+k) % p
    present = np.zeros(p, bool)
    present[(row*row) % p] = True
    use = present[I] & present[J]
    ii, jj = I[use], J[use]
    den = k*(t-5*k*k)
    ceil = lambda a,b: (a+b-1)//b
    tail = ceil(2*H*t, (K+1)*(t-5*(K+1)**2)) if K < p//2 else 0
    assert 2*H*t + p*t < 2**63 and K*(2*H*t+1) < 2**63
    b = present.astype(np.int64)*H
    for step in range(1, 17):
        ub = np.where(use, ceil((b[I]+b[J])*t, den), 0)
        win = ub.argmax(axis=1)
        best = np.maximum(ub[row,win], tail)
        ub[row,win] = 0
        second = np.maximum(ub.max(axis=1), tail)
        other = np.broadcast_to(best[:,None], I.shape).copy()
        other[row,win] = second
        cap = (k*other)[use]
        new = b.copy()
        np.minimum.at(new, ii, cap)
        np.minimum.at(new, jj, cap)
        if new.max() < H:
            return step
        if np.array_equal(new, b):
            break
        b = new
    return 0

start = monotonic()
hist, missed, tested = Counter(), [], []
for p in range(47, 5000, 16):
    if any(p % s == 0 for s in range(2, isqrt(p)+1)):
        continue
    n = bounded_screen(p)
    hist[n] += 1
    tested.append(p)
    if not n:
        missed.append(p)
    if monotonic()-start > 35:
        break
print("complete prefix of primes =15 mod 16 from 47 through", tested[-1],
      "tested", len(tested), "round histogram", dict(sorted(hist.items())),
      "unresolved", missed, flush=True)
```
