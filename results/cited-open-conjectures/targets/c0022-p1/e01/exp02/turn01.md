```python
from collections import Counter, deque
from fractions import Fraction as F
from math import comb
import sympy as sp

def C(n, r):
    return comb(n, r) if 0 <= r <= n else 0

def two_walks(n, t, h):
    # Ordered pairs of generators summing to a fixed nonzero word of weight h.
    same_t = C(h, h//2) * C(n-h, t-h//2) if h % 2 == 0 else 0
    return (2*(h == 2) + 2*(n-h)*(h == t-1)
            + 2*h*(h == t+1) + same_t)

def local_obstruction(n, t):
    if two_walks(n, t, 1) != two_walks(n, t, t):
        return True
    counts = {two_walks(n, t, h) for h in {2, 4, t+1}
              if h <= n and h not in (1, t)}
    return len(counts - {0}) > 1

def screen(n, t):
    rows = []
    for h in range(n+1):
        row = Counter()
        for w in (1, t):
            for r in range(max(0, w+h-n), min(h, w)+1):
                row[h+w-2*r] += C(h, r)*C(n-h, w-r)
        rows.append(row)
    depth = {0: 0}
    q = deque([0])
    while q:
        h = q.popleft()
        for l in rows[h]:
            if l not in depth:
                depth[l] = depth[h]+1
                q.append(l)
    assert len(depth) == n+1
    d = max(depth.values())
    shells = [[] for _ in range(d+1)]
    signatures = {}
    for h, i in depth.items():
        shells[i].append(h)
        counts = Counter()
        for l, v in rows[h].items():
            counts[depth[l]] += v
        sig = (counts[i-1], counts[i], counts[i+1])
        if i in signatures and signatures[i] != sig:
            return None
        signatures[i] = sig

    def K(j, a):
        return sum((-1)**r*C(a, r)*C(n-a, j-r)
                   for r in range(max(0, j+a-n), min(a, j)+1))
    spectrum = [n-2*a+K(t, a) for a in range(n+1)]
    theta = max(spectrum[1:])
    a = spectrum.index(theta)
    u = [F(sum(K(h, a) for h in L), sum(C(n, h) for h in L)) for L in shells]
    assert u[0] == 1 and u[1] == F(theta, spectrum[0])
    R = [i*i*(1-u[1])/(1-u[i]) for i in range(1, d+1)]
    winners = [i for i in range(1, d+1) if R[i-1] == max(R)]
    return d, theta, a, u, R, winners, [sorted(L) for L in shells]

N = 256
stats = Counter()
for n in range(3, N+1):
    for t in range(2, n):
        stats["tested"] += 1
        if local_obstruction(n, t):
            stats["local rejection"] += 1
            continue
        result = screen(n, t)
        if result is None:
            stats["full-shell rejection"] += 1
            continue
        d, theta, a, u, R, winners, shells = result
        stats["survivors"] += 1
        if t == 2:
            stats["t=2"] += 1
            assert d == (n+1)//2 and theta == n*(n-3)//2
            assert u == [1-F(4*i, n+1) for i in range(d+1)]
            assert R == list(range(1, d+1))
        else:
            print((n,t), "shells", shells, "theta1", theta, "character weight", a,
                  "u", list(map(str,u)), "R", list(map(str,R)), "winners", winners)
        if not set(winners).intersection((d-1, d)):
            print("COUNTEREXAMPLE", n, t, result)
            stats["counterexamples"] += 1
print("Bound", N, dict(stats))

# Symbolic local obstructions beyond the finite screen.
x = sp.symbols("n")
for t in (3, 5):
    m2 = 2 + 2*sp.binomial(x-2,t-1) + (2*(x-2) if t == 3 else 0)
    m4 = 6*sp.binomial(x-4,t-2) + (8 if t == 3 else 2*(x-4))
    print("t =", t, "two_walks(2) - two_walks(4) =",
          sp.factor(sp.expand_func(m2-m4)))
```
