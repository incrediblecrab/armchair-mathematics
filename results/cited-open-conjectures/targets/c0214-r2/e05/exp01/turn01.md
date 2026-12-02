```python
from fractions import Fraction
from math import factorial, lcm

def filling_counts(r, s, b):
    # A threshold ideal, united with the deleted inner staircase, has
    # strict row lengths between lo and hi (padded by trailing zeros).
    lo = tuple(max(s-i, 0) for i in range(r))
    hi = tuple(b-i for i in range(r))

    def ideals(p=(), cap=b):
        i = len(p)
        if i == r:
            yield p
            return
        for a in range(lo[i], min(cap, hi[i])+1):
            yield from ideals(p+(a,), max(a-1, 0))

    states = list(ideals())
    index = {p: j for j, p in enumerate(states)}
    assert states[0] == lo and states[-1] == hi
    groups = {}
    for j, p in enumerate(states):
        for i, a in enumerate(p):
            if a > lo[i]:
                k = index.get(p[:i] + (a-1,) + p[i+1:])
                if k is not None:
                    groups.setdefault((i, a), []).append((j, k))

    # From any ideal to any containing ideal there is exactly one path
    # adding the missing cells in row-major order. One pass thus applies Z.
    edges = [edge for cell in sorted(groups) for edge in groups[cell]]
    v = [0]*len(states)
    v[0] = 1
    g = [v[-1]]
    for _ in range(sum(hi)-sum(lo)):
        for j, k in edges:
            v[j] += v[k]
        g.append(v[-1])
    assert g[:3] == [0, 1, len(states)]
    return g

def differences(values):
    c = []
    while values:
        c.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return c

def scaled_monomials(c, shift):
    # Return n! times the coefficients of sum_k c[k] binom(t-shift,k).
    n = len(c)-1
    scale, basis, out = factorial(n), [1], [0]*(n+1)
    for k, ck in enumerate(c):
        w = scale*ck
        for j, x in enumerate(basis):
            out[j] += w*x
        if k < n:
            basis = [u-(shift+k)*v for u, v in zip([0]+basis, basis+[0])]
            scale //= k+1
    return out

def derivative(p, x):
    y = 0
    for j in range(len(p)-1, 0, -1):
        y = x*y + j*p[j]
    return Fraction(y, factorial(len(p)-1))

results = {}
for r in range(8, 11):
    for s in (2, 3, 4):
        for b in range(r+2, r+5):
            key = (r, s, b)
            g = filling_counts(*key)
            c = differences(g)
            gp = scaled_monomials(c, 0)
            # Two backward differences send binom(t,k) to binom(t-2,k-2).
            fp = scaled_monomials(c[2:], 2)
            d = len(fp)-1
            den = factorial(d)
            h = Fraction(fp[1], den)
            slopes = tuple(derivative(gp, x) for x in (0, -1, -2))
            assert h == slopes[0] - 2*slopes[1] + slopes[2]
            assert fp[0] == 0 and sum(fp) == den
            assert sum(a << j for j, a in enumerate(fp)) == (g[2]-2)*den
            bad = [j for j in range(1, d+1) if fp[j] <= 0]
            ratio = (2*slopes[1]-slopes[2])/slopes[0] if slopes[0] else None
            results[key] = (h, ratio, slopes, g[2], d, bad)
            print(key, "d =", d, "H =", h, "nonpositive degrees =", bad, flush=True)

least = min(results, key=lambda k: results[k][0])
ratios = [k for k in results if results[k][1] is not None]
closest = max(ratios, key=lambda k: results[k][1]) if ratios else None
for label, k in (("first test", (8, 3, 11)), ("minimum H", least),
                 ("largest correction/G'(0)", closest)):
    if k is not None:
        h, ratio, slopes, ideals, d, bad = results[k]
        D = lcm(*range(1, d+1))
        assert (D*h).denominator == 1
        print(label, k, "ideals(R) =", ideals, "G' at 0,-1,-2 =", slopes,
              "correction/G'(0) =", ratio, "D*H =", D*h)
print("Shapes:", len(results), "nonconstant coefficients checked:",
      sum(x[4] for x in results.values()))
```
