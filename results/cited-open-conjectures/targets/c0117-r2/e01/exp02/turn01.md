```python
from functools import cache
from math import comb, factorial, prod
import sympy as sp

R = 16
G = (0, 1, 4, 16)

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for rest in partitions(n-a, a):
            yield (a,) + rest

@cache
def tails(j):
    result = []
    for mu in partitions(j, j):
        w = mu[0] if mu else 0
        heights = tuple(sum(a >= c for a in mu) for c in range(1, w+1))
        hooks = prod(a-c + heights[c-1]-i
                     for i, a in enumerate(mu) for c in range(1, a+1))
        result.append((w, heights, hooks))
    return result

@cache
def b(s, j):
    k = s-j
    if k < 1:
        return 0
    total = 0
    for w, heights, hooks in tails(j):
        if w > k:
            continue
        den = hooks * factorial(k-w) * prod(k-c+h for c, h in enumerate(heights))
        f, rem = divmod(factorial(s), den)
        assert rem == 0
        total += f*f
    return total

def products(r, g, t):
    left = sum(b(t-1, j)*b(t+g+1, r-j) for j in range(r+1))
    right = sum(b(t, j)*b(t+g, r-j) for j in range(r+1))
    return left, right

def D(r, g, t):
    a, b_ = products(r, g, t)
    return a-b_

for s in range(2, R+2):
    assert sum(b(s, j) for j in range(s)) == factorial(s)
    assert b(s, s-1)+b(s, s-2) == comb(2*s, s)//(s+1)

x = sp.Symbol("x")  # x = t - (2r+1)
X = sp.Poly(x, x, domain=sp.ZZ)
negative = []
totals = [0, 0, 0]  # negative, zero, positive on finite prefixes
newton_min = None
max_root = None
stable_positive_newton = 0
prefix_positive_min = None

print("g order:", G)
print("r | prefix zeros | stable degrees | real root counts (with multiplicity) | largest root upper bound in shifted coordinates")
for r in range(2, R+1):
    start, N = 2*r+1, 2*r
    zeros, degrees, root_counts, upper_bounds = [], [], [], []
    for g in G:
        prefix = [(t, D(r, g, t)) for t in range(2, start)]
        zeros.append(sum(v == 0 for t, v in prefix))
        for t, v in prefix:
            totals[0 if v < 0 else 1 if v == 0 else 2] += 1
            if v < 0:
                negative.append((r, g, t, 2*t+g-r, *products(r, g, t)))
            if v > 0 and (prefix_positive_min is None or v < prefix_positive_min[0]):
                prefix_positive_min = (v, r, g, t)

        row = [D(r, g, start+h) for h in range(N+1)]
        coeff = []
        while row:
            coeff.append(row[0])
            row = [v-u for u, v in zip(row, row[1:])]
        deg = max(k for k, c in enumerate(coeff) if c)
        degrees.append(deg)
        low = min(coeff[:deg+1])
        if newton_min is None or low < newton_min[0]:
            newton_min = (low, r, g, coeff.index(low))
        stable_positive_newton += int(low > 0)

        # Q(x) = N! D(start+x), reconstructed in the falling-factorial basis.
        scale = factorial(N)
        Q = sp.Poly(0, x, domain=sp.ZZ)
        for k in range(deg, -1, -1):
            Q = Q*(X-k) + coeff[k]*(scale//factorial(k))
        assert Q.eval(N+1) == scale*D(r, g, start+N+1)
        p = Q.primitive()[1]
        roots = p.intervals(eps=sp.Rational(1, 16))
        root_counts.append(sum(mult for _, mult in roots))
        hi = max((z[1] for z, mult in roots), default=None)
        upper_bounds.append(str(hi) if hi is not None else "-")
        if hi is not None and (max_root is None or hi > max_root[0]):
            max_root = (hi, r, g)

        # At and beyond H, there are no roots. Check all earlier stable
        # integers and one point on that final constant-sign interval.
        H = max(0, int(sp.floor(hi))+1) if hi is not None else 0
        for h in range(H+1):
            if Q.eval(h) < 0:
                t = start+h
                a, b_ = products(r, g, t)
                assert a-b_ == Q.eval(h)//scale
                negative.append((r, g, t, 2*t+g-r, a, b_))
                break
        if (r, g) in ((2, 0), (16, 16)):
            print("Newton example (r,g,start,c0,c_degree):",
                  (r, g, start, coeff[0], coeff[deg]), flush=True)
    print(r, zeros, degrees, root_counts, upper_bounds, sep=" | ", flush=True)

print("prefix counts (-,0,+):", totals, "smallest positive (value,r,g,t):", prefix_positive_min)
print("rays with strictly positive Newton coefficients through degree:", stable_positive_newton)
print("minimum such coefficient (value,r,g,k):", newton_min)
print("largest shifted root upper bound (bound,r,g):", max_root)
print("counterexamples (r,g,t,d,left,right):", negative)
```
