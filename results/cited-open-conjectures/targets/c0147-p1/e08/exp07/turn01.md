```python
from collections import Counter
from itertools import permutations
from math import comb

# A Counter represents a product of (1-q^a t^b)^e, including negative e.
def height(shape, j):
    return sum(w >= j for w in shape)

def strip(old, new):
    f = Counter()
    for i, w in enumerate(old):
        if w == new[i]:
            continue
        for j in range(1, w + 1):
            h = height(old, j)
            if h != height(new, j):
                continue
            l = h - i - 1
            a, A = w - j, new[i] - j
            # Bhattacharya (22): b_old(cell)/b_new(cell).
            f[a, l + 1] += 1
            f[A + 1, l] += 1
            f[a + 1, l] -= 1
            f[A, l + 1] -= 1
    return f

def signed_chains(r):
    A, B, m = 5*r, 4*r, 3*r
    mu = (A, B)
    integral = Counter((w-j, height(mu, j)-i)
                       for i, w in enumerate(mu) for j in range(1, w+1))
    rho = (2, 1, 0)
    for p in permutations(range(3)):
        sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        x, y, z = (m + rho[i] - rho[p[i]] for i in range(3))
        for u in range(B, A+1):
            v = x + y - u
            if not (u >= x >= v >= 0 and B >= v):
                continue
            assert A + B - u - v == z
            middle = (u, v)
            f = integral.copy()
            f.update(strip((x,), middle))
            f.update(strip(middle, mu))
            yield sign, f

def expand(chains, D, T, k=None):
    """Truncate mod (q^(D+1),t^(T+1)); optional specialization before truncation."""
    out = [[0]*(D+1) for _ in range(T+1)]
    for sign, factors in chains:
        g = [[0]*(D+1) for _ in range(T+1)]
        g[0][0] = sign
        for (a, b), e in factors.items():
            if k is not None:
                a, b = a + k*b, 0
            assert a or b
            if not e or a > D or b > T:
                continue
            if e > 0:
                rows, cols, s = range(T, b-1, -1), range(D, a-1, -1), -1
            else:
                rows, cols, s = range(b, T+1), range(a, D+1), 1
            for _ in range(abs(e)):
                for i in rows:
                    dst, src = g[i], g[i-b]
                    for j in cols:
                        dst[j] += s*src[j-a]
        for i in range(T+1):
            for j in range(D+1):
                out[i][j] += g[i][j]
    return out

all_values = []
quadratic_nonzero = 0
for r in (2, 3, 4):
    n, delta = 9*r, 3*r
    chains = list(signed_chains(r))
    # (2.3)-(2.4): inv <= n(mu'), so this covers the whole q range.
    D = comb(5*r, 2) + comb(4*r, 2)
    F = expand(chains, D, 2)
    low = expand(chains, delta-1, delta-1)
    assert all(low[i][a] == 0 for i in range(delta) for a in range(delta-i))
    print("r =", r, "first (q-degree, coefficient) in t-layers 0,1,2:",
          [next(((a, c) for a, c in enumerate(row) if c), None) for row in F])
    for k in (3, 4, 5, 6):
        lo, hi = delta + 2*(k-1), delta + 3*(k-1)-1
        direct = expand(chains, hi, 0, k=k)[0]
        # Independent extraction of the normalized coefficients after specialization.
        for _ in range(n):
            for d in range(1, hi+1):
                direct[d] += direct[d-1]
        vals, quad = [], []
        for d in range(lo, hi+1):
            layer = [sum(F[i][a]*comb(d-k*i-a+n-1, n-1)
                         for a in range(d-k*i+1)) for i in range(3)]
            assert sum(layer) == direct[d], (r, k, d, layer, direct[d])
            vals.append(sum(layer))
            quad.append(layer[2])
        all_values.extend(vals)
        quadratic_nonzero += sum(c != 0 for c in quad)
        print(" k =", k, "degrees", (lo, hi), "normalized:", vals, "t^2 contribution:", quad)
print("total, negative, zero, positive, nonzero quadratic contributions:",
      len(all_values), sum(c < 0 for c in all_values), all_values.count(0),
      sum(c > 0 for c in all_values), quadratic_nonzero)
```
