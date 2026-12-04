```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial, prod
import numpy as np

# Independent check on the original mu, without duality, complementation,
# Macdonald branching, finite-field evaluations, or Weyl subtraction.
mu = (8, 6, 4, 2)
k = 3
n = sum(mu)

def partitions(s, hi):
    if s == 0:
        yield ()
    for i in range(min(s, hi), 0, -1):
        for tail in partitions(s-i, i):
            yield (i,) + tail

def conjugate(a):
    return tuple(sum(b >= j for b in a) for j in range(1, max(a)+1))

classes = list(partitions(n, n))
def dominated(a, b):
    return all(x <= y for x, y in zip(accumulate(a+(0,)*n), accumulate(b+(0,)*n)))

lower = [a for a in classes if a != mu and dominated(a, mu)]
nus = [(9, 9, 2), (9, 8, 3), (8, 8, 4)]
target = [lower.index(conjugate(v)) for v in nus]

@cache
def strips(a, r):
    l = len(a)
    beta = tuple(v+l-1-i for i, v in enumerate(a))
    out = []
    for i, x in enumerate(beta):
        y = x-r
        if y < 0 or y in beta:
            continue
        sign = (-1)**sum(y < v < x for v in beta)
        b = sorted(beta[:i]+(y,)+beta[i+1:], reverse=True)
        b = tuple(v-l+1+j for j, v in enumerate(b))
        out.append((sign, tuple(v for v in b if v)))
    return out

@cache
def chi(a, typ):
    if not typ:
        return int(not a)
    return sum(s*chi(b, typ[1:]) for s, b in strips(a, typ[0]))

T = np.array([[chi(a, typ) for typ in classes] for a in lower], dtype=object)
top = np.array([chi(mu, typ) for typ in classes], dtype=object)
chi.cache_clear()
strips.cache_clear()
den = factorial(n)
mass = np.array([den//prod(r**m*factorial(m) for r, m in Counter(t).items())
                 for t in classes], dtype=object)
assert sum(mass*top*top) == den and not any(T @ (mass*top))

# (1.1) fixes the leading Schur coefficient as the normalized hook product.
hook = [row-j+k*(1+sum(b >= j for b in mu[i+1:]))
        for i, row in enumerate(mu) for j in range(1, row+1)]
L = np.array([1], dtype=object)
for h in hook:
    L = np.convolve(L, np.ones(h, dtype=object))
H = len(L)-1

# w[d,t] is [q^d] prod_{r in t} (1-q^r)/(1-q^(kr)), from (2.1).
w = np.zeros((H+1, len(classes)), dtype=object)
for col, typ in enumerate(classes):
    u = [1]+[0]*H
    for r in typ:
        for d in range(H, r-1, -1):
            u[d] -= u[d-r]
        for d in range(k*r, H+1):
            u[d] += u[d-k*r]
    w[:, col] = u

# At q=0 the Schur Gram matrix is the identity. At degree d,
# orthogonality to every strictly dominated Schur therefore determines
# each unknown coefficient directly from already computed degrees.
V = np.zeros_like(w)
V[0] = top
out = [[0] for _ in target]
for d in range(1, H+1):
    known = (w[1:d+1]*V[d-1::-1]).sum(axis=0)
    rhs = -(T @ (mass*known))
    assert not any(rhs % den)
    a = rhs // den
    V[d] = L[d]*top + a @ T
    for seq, i in zip(out, target):
        seq.append(a[i])

print("original Gram calculation:", "mu", mu, "k", k, "H", H,
      "power-sum classes", len(classes), "strictly lower Schurs", len(lower))
for nu, seq in zip(nus, out):
    supp = [d for d, v in enumerate(seq) if v]
    assert seq == seq[::-1]
    print("lambda", conjugate(nu), "range", (supp[0], supp[-1]),
          "positive", sum(v > 0 for v in seq), "negative", sum(v < 0 for v in seq),
          "first3", seq[supp[0]:supp[0]+3], "middle", seq[H//2],
          "C(1)", sum(seq))
```
