```python
from collections import Counter
from functools import lru_cache
from math import isqrt
import sympy as sp

# G consists of P_(2k) and one new vertex adjacent to t distinct path vertices.
# Q(G) = sum_edges f(d_u,d_v) = |V(G)| - 2R(G).
def f(a, b):
    return (1/sp.sqrt(a) - 1/sp.sqrt(b))**2

def below(x, y):
    assert sp.simplify(y - x).is_positive is True, (x, y)

F = sp.Rational
deficit = F(3, 2) - sp.sqrt(2)
assert sp.simplify(f(1, 2) - deficit) == 0
print("Parent deficit rad-R: P2 = 0; P_(2k), k>=2 =", deficit)

# On the old path, at most two edges meet a degree-one vertex.
# Every remaining nonzero term meets a degree-three path vertex, of
# which there are at most t, each incident with two old path edges.
for d in (1, 2, 3):
    below(f(1, d), F(1, 5))
below(f(2, 3), F(1, 50))
path_Q = lambda t: 2*F(1, 5) + 2*t*F(1, 50)

# A spoke's path endpoint has degree 2 or 3. For t >= 6 its Q term
# is < 1/2 since 0 < 1/sqrt(t) <= 1/sqrt(d) <= 1/sqrt(2).
for t in range(1, 6):
    spoke = F(1, 5) if t == 1 else F(7, 100)
    for d in (2, 3):
        below(f(t, d), spoke)
    upper = path_Q(t) + t*spoke
    below(upper, 1)
    print("t =", t, ": Q <", upper, "; hence R > k >= rad")

# Extend the t spokes (a forest) to a spanning tree. It has at least t
# leaves, so n-2rad >= t-2. Verify the affine bound for every t >= 6.
t = sp.symbols("t", integer=True)
slack = sp.expand(t - 2 - path_Q(t) - t/2)
below(0, slack.subs(t, 6))
below(0, slack.coeff(t))
print("t >= 6: (t-2) - upper_bound(Q) =", slack, "> 0")
print("Thus EVERY even-path deletion exception has R(G)>rad(G),"
      " even when R(G)<R(parent).")

# Independently enumerate neighbor sets up to path reversal. Integer
# BFS gives eccentricities. Outward radical bounds shortlist minima;
# the final comparison uses exact SymPy radicals, never floats.
B = 1 << 100
@lru_cache(None)
def unit(q):
    return isqrt(B*B // q)

def eccentricities(adj):
    ecc = []
    for i in range(len(adj)):
        seen = front = 1 << i
        e = -1
        while front:
            e += 1
            near = 0
            while front:
                b = front & -front
                front ^= b
                near |= adj[b.bit_length()-1]
            front = near & ~seen
            seen |= front
        assert seen.bit_count() == len(adj)
        ecc.append(e)
    return tuple(ecc)

def expr(key):
    r, counts = key
    return sum(c/sp.sqrt(q) for q, c in counts) - r

for p in range(2, 15, 2):
    base = [((1 << (i-1)) if i else 0) |
            ((1 << (i+1)) if i+1 < p else 0) for i in range(p)]
    best_upper = None
    shortlisted = {}
    tested = 0
    for mask in range(1, 1 << p):
        rev = int(format(mask, f"0{p}b")[::-1], 2)
        if mask > rev:
            continue
        tested += 1
        adj = [a | (((mask >> i) & 1) << p) for i, a in enumerate(base)] + [mask]
        deg = [a.bit_count() for a in adj]
        ecc = eccentricities(adj)
        r = min(ecc)
        qcounts = Counter(deg[i]*deg[i+1] for i in range(p-1))
        qcounts.update(deg[p]*deg[i] for i in range(p) if mask >> i & 1)
        lo = sum(c*unit(q) for q, c in qcounts.items()) - B*r
        hi = lo + sum(qcounts.values())
        assert lo > 0
        if best_upper is None or lo <= best_upper:
            key = (r, tuple(sorted(qcounts.items())))
            shortlisted.setdefault(key, (lo, mask, ecc))
            best_upper = hi if best_upper is None else min(best_upper, hi)
    contenders = [key for key, (lo, _, _) in shortlisted.items() if lo <= best_upper]
    best = contenders[0]
    for key in contenders[1:]:
        diff = sp.simplify(expr(key) - expr(best))
        assert diff.is_zero or diff.is_positive or diff.is_negative
        if diff.is_negative:
            best = key
    _, mask, ecc = shortlisted[best]
    print("path order", p, "tested", tested, "minimum R-rad", sp.expand(expr(best)),
          "new vertex neighbors (0-based)", [i for i in range(p) if mask >> i & 1],
          "degree-product multiplicities", dict(best[1]), "eccentricities", ecc)
```
