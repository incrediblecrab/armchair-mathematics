```python
import sys, time, random, math
import numpy as np
import sympy as sp
from collections import defaultdict, Counter

x = sp.Symbol("x")

def binary_flats(vectors):
    """Return all flats as (ground-set bit mask, rank)."""
    vectors = tuple(vectors)
    n = len(vectors)
    bottom = sum(1 << i for i, v in enumerate(vectors) if not v)
    levels = [[(bottom, ())]]
    seen = {bottom}
    answer = []
    while levels[-1]:
        nxt = []
        for mask, basis in levels[-1]:
            answer.append((mask, len(basis)))
            groups = {}
            for i, v in enumerate(vectors):
                if mask >> i & 1:
                    continue
                w = v
                for b in basis:
                    w = min(w, w ^ b)
                groups[w] = groups.get(w, 0) | (1 << i)
            for w, added in groups.items():
                newmask = mask | added
                if newmask not in seen:
                    seen.add(newmask)
                    newbasis = tuple(sorted(basis + (w,), reverse=True))
                    nxt.append((newmask, newbasis))
        if not nxt:
            break
        levels.append(nxt)
    return answer

def eulerian(n):
    a = [1]
    for k in range(2, n + 1):
        b = [0] * k
        for j, c in enumerate(a):
            b[j] += (j + 1) * c
            b[j + 1] += (k - j - 1) * c
        a = b
    return a

def boolean_augmented(n):
    p = [1] + [0] * n
    for k in range(1, n + 1):
        for j, c in enumerate(eulerian(k)):
            p[j + 1] += math.comb(n, k) * c
    return p

def dual_chow(flats, n, return_aug=False):
    """Exact integer incidence-algebra recurrence from Proposition 4.6."""
    flats = sorted(flats, key=lambda z: z[1])
    rank = flats[-1][1]
    polynomials = {}
    previous = []
    boolean = [boolean_augmented(k) for k in range(rank + 1)]
    for mask, k in flats:
        if mask.bit_count() == k:
            f = boolean[k][:]
        else:
            sums = [[0] * (j + 1) for j in range(k)]
            if (1 << mask.bit_count()) < 2 * len(previous):
                sub = (mask - 1) & mask
                while True:
                    item = polynomials.get(sub)
                    if item is not None:
                        j, p = item
                        for q, c in enumerate(p):
                            sums[j][q] += c
                    if sub == 0:
                        break
                    sub = (sub - 1) & mask
            else:
                for sub, j in previous:
                    if sub & mask == sub:
                        for q, c in enumerate(polynomials[sub][1]):
                            sums[j][q] += c
            f = [0] * (k + 1)
            for j, p in enumerate(sums):
                d = k - j
                sign = -((-1) ** d)
                for q, c in enumerate(p):
                    for h in range(d + 1):
                        f[q + h] += sign * c
        polynomials[mask] = (k, f)
        previous.append((mask, k))
    top = flats[-1][0]
    h = polynomials[top][1][:]
    for mask, k in flats[:-1]:
        d = rank - k
        for j, c in enumerate(polynomials[mask][1]):
            h[d + j] += (-1) ** d * c
    assert h[-1] == 0
    h.pop()
    assert h == h[::-1]
    return (h, polynomials[top][1]) if return_aug else h

def gamma_coefficients(h):
    d = len(h) - 1
    remainder = h[:]
    g = []
    for i in range(d // 2 + 1):
        c = remainder[i]
        g.append(c)
        for j in range(d - 2*i + 1):
            remainder[i+j] -= c * math.comb(d - 2*i, j)
    assert not any(remainder)
    return g

def bad_gamma(g):
    if len(g) <= 2:
        return False
    if len(g) == 3:
        return g[1] ** 2 < 4 * g[0] * g[2]
    roots = np.polynomial.polynomial.polyroots(np.array(g, dtype=float))
    return any(abs(z.imag) > 1e-5 * max(1, abs(z.real)) or z.real > 1e-7 for z in roots)

print("Python", sys.version.split()[0])
print("U3,4:", dual_chow(binary_flats([1, 2, 4, 7]), 4))
print("Boolean rank 5:", dual_chow(binary_flats([1, 2, 4, 8, 16]), 5))

random.seed(730031)
start = time.time()
trials = Counter()
candidate = None
best = (float("inf"), None)
while time.time() - start < 230:
    r = random.choice(range(5, 10))
    n = random.randint(r + 2, min(r + 7, 17, 2**r - 1))
    extra = random.sample([v for v in range(1, 2**r) if v & (v-1)], n-r)
    vectors = [1 << i for i in range(r)] + extra
    flats = binary_flats(vectors)
    h = dual_chow(flats, n)
    g = gamma_coefficients(h)
    trials[(r, n)] += 1
    if len(g) == 3 and g[0] * g[2]:
        ratio = g[1]**2 / (4*g[0]*g[2])
        if ratio < best[0]:
            best = (ratio, (vectors, h, g))
    if bad_gamma(g):
        candidate = (vectors, h, g)
        print("CANDIDATE:", candidate, flush=True)
        break
print("Trials:", sum(trials.values()), "elapsed:", round(time.time()-start, 2))
print("By rank:", dict(Counter({r: sum(v for (rr,n),v in trials.items() if rr==r) for r in range(5,10)})))
print("Closest quadratic gamma discriminant ratio:", best)
print("Candidate:", candidate)
```

