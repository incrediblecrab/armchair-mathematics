```python
from fractions import Fraction as F
from math import comb, factorial
from itertools import product

def times_linear(p, c, m):
    q = [0] * (len(p) + 1)
    for k, v in enumerate(p):
        q[k] += c*v
        q[k+1] += m*v
    return q

def interpolate(xs, ys):
    dd = list(ys)
    for j in range(1, len(dd)):
        for i in range(len(dd)-1, j-1, -1):
            dd[i] = (dd[i] - dd[i-1]) / (xs[i] - xs[i-j])
    p = [dd[-1]]
    for i in reversed(range(len(dd)-1)):
        p = times_linear(p, -xs[i], 1)
        p[0] += dd[i]
    return p

def evaluate(p, x):
    y = 0
    for v in reversed(p):
        y = y*x + v
    return y

def transfers(pred):
    ideals = [0]
    for k, need in enumerate(pred):
        bit = 1 << k
        ideals.extend([s | bit for s in ideals if s & need == need])
    index = {s: i for i, s in enumerate(ideals)}
    edges = []
    for k in range(len(pred)):
        bit = 1 << k
        edges.append([(index[s ^ bit], i) for i, s in enumerate(ideals)
                      if s & bit and (s ^ bit) in index])
    assert ideals[-1] == (1 << len(pred)) - 1
    return len(ideals), edges

def counts(n, edges, layers):
    v = [1] + [0]*(n-1)
    result = [v[-1]]
    for _ in range(layers):
        for group in edges:
            for i, j in group:
                v[j] += v[i]
        result.append(v[-1])
    return result

def recover(pred, h):
    d = len(pred)
    gdeg, e = divmod(d-h, 2)
    n, edges = transfers(pred)
    weak = counts(n, edges, gdeg+2)
    strict = counts(n, edges[::-1], h+1)
    assert strict[:h] == [0]*h and strict[h:h+2] == [1, n]
    assert weak[:3] == [0, 1, n]

    ts = range(1, gdeg+2)
    xs = [t*(t+h-1) for t in ts]
    ys = [F(weak[t], comb(t+h-1, h)*(2*t+h-1)**e) for t in ts]
    g = interpolate(xs, ys)
    p = [g[-1]]
    for c in reversed(g[:-1]):
        p = [c] + times_linear(p, h-1, 1)
    if e:
        p = times_linear(p, h-1, 2)
    for j in range(h):
        p = times_linear(p, j, 1)
    p = [F(c, factorial(h)) for c in p]
    assert len(p) == d+1 and p[0] == 0 and p[-1] > 0
    assert p[1] == F((h-1)**e, h)*g[0]
    assert all(evaluate(p, t) == w for t, w in enumerate(weak))
    return n, g[0], p

# The same interpolation must detect the known non-diagram negative control.
assert recover([0, 1, 1, 1, 1], 2)[2][1] == F(-1, 30)

T = [(i, j) for i in range(1, 19) for j in range(i, 19)]
def partition(S):
    lengths = tuple(sum(r == i for r, j in S) for i in range(1, 19))
    parts = tuple(k for k in lengths if k)
    assert all(x > y for x, y in zip(parts, parts[1:]))
    assert S == {(i, j) for i, k in enumerate(parts, 1) for j in range(i, i+k)}
    return parts

def test(a, b):
    M = {(1, 17), (a, 18-a), (9, 9)}
    K = {(8, 18), (b, 26-b), (13, 13)}
    outer = {(i, j) for i, j in T if any(i <= r and j <= c for r, c in K)}
    cells = {(i, j) for i, j in outer if any(i >= r and j >= c for r, c in M)}
    lam, mu = partition(outer), partition(outer-cells)
    assert {(i,j) for i,j in cells if (i-1,j) not in cells and (i,j-1) not in cells} == M
    assert {(i,j) for i,j in cells if (i+1,j) not in cells and (i,j+1) not in cells} == K
    bit = {x: 1 << k for k, x in enumerate(sorted(cells))}
    pred = [bit.get((i-1,j), 0) | bit.get((i,j-1), 0) for i,j in sorted(cells)]
    n, g0, p = recover(pred, 9)
    bad = [(r, v) for r, v in enumerate(p) if v < 0]
    print(f"a={a} b={b} d={len(cells)} ideals={n} G(0)={g0} slope={p[1]} "
          f"positive={sum(v>0 for v in p)} negative={bad}", flush=True)
    if bad:
        print("candidate lambda, mu:", lam, mu, flush=True)
    return g0, p[1], len(cells), lam, mu

R = {key: test(*key) for key in product((4,5,6), (9,10,12))}
key = min(R, key=lambda k: R[k][1])
print("minimum slope:", key, R[key][1], "lambda, mu:", R[key][3:])
print("total nonconstant coefficients:", sum(v[2] for v in R.values()))
for field in (0, 1):
    print(("G(0)", "slope")[field], "increasing order:", sorted(R, key=lambda k: R[k][field]))
```
