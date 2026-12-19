```python
from itertools import combinations, product
import sympy as sp

u = sp.symbols("u", nonnegative=True, integer=True)
d = 4 + u

# Lower bound from the X-clique minus the entire available surplus.
margins = {
    "unique, cw missing in G": (d-1)*(d-3) - (2*d-6),
    "unique, cw present, w in clique": (d-1)*(d-2) - (2*d-4),
    "unique, cw present, w outside clique": d*(d-2) - (2*d-4),
    "nonunique, shared c": (d-1)*(d-3) - (d-2),
}
for name, expr in margins.items():
    poly = sp.Poly(expr, u)
    assert poly.eval(0) > 0 and all(z >= 0 for z in poly.all_coeffs())
    print("d=4+u:", name, "margin =", poly.as_expr())

def edge(i, j):
    return tuple(sorted((i, j)))

def covers(V, E):
    return [frozenset(C) for C in combinations(V, 2)
            if all(C[0] in e or C[1] in e for e in E)]

def signature(V, E, C):
    c, w = sorted(C)
    counts = [0]*4
    for z in V-C:
        counts[int(edge(c,z) in E) + 2*int(edge(w,z) in E)] += 1
    return (int(edge(c,w) in E), counts[0], max(counts[1:3]),
            min(counts[1:3]), counts[3])

def omega_in_G(W, J):
    return max(len(Q) for r in range(len(W)+1) for Q in combinations(W,r)
               if all(edge(x,y) not in J for x,y in combinations(Q,2)))

# f=2 forces a=2L and b=0. Distinct size-two profiles must be
# adjacent across classes: even after insertion no X vertex or v can
# be a center. Each class therefore has complement of size at most 2.
# With >=2 classes this also bounds each class size by 2.
largest = max(i+j for i in (1,2) for j in (1,2))
print("f=2: maximum L with different profiles =", largest, "; required L >= 7")
# With one profile C, its vertices see no X. Test their degree deficits
# for both two-edge shapes, allowing isolated vertices in the cover.
for J in [{(0,1),(0,2)}, {(0,1),(2,3)}]:
    V = frozenset(range(6))  # includes >=2 isolate representatives
    deficits = [max(sum(z in e for e in J) for z in C) for C in covers(V,J)]
    assert min(deficits) > 0
    print("f=2:", sorted(J), "one-profile minimum forced degree deficit =", min(deficits))

# A star of degree >=3 has every two-cover through its center.
# At d=3 the upper bound 2f-d-4 is already negative.
print("three-edge star: b upper bound =", 2*3-3-4)

# What remains has cover number two and maximum degree <=3.
# An isolate of J would be universal in G: no two-cover can contain it.
# For ANY marked cover {0,1}, every outside vertex thus has type
# 10, 01 or 11, and there are at most six outside vertices.
seen = set()
totals = {"unique": 0, "nonunique": 0}
for eps,i,j,h in product(range(2), range(4), range(4), range(4)):
    s = i+j+h
    if i < j or s < 4 or max(eps+i+h, eps+j+h) > 3:
        continue
    V = frozenset(range(s+2))
    J = {(0,1)} if eps else set()
    for z in range(2,2+i):
        J.add((0,z))
    for z in range(2+i,2+i+j):
        J.add((1,z))
    for z in range(2+i+j,2+s):
        J.update([(0,z),(1,z)])
    deg = {z:sum(z in e for e in J) for z in V}
    f = len(J)
    if f < 3 or min(deg.values()) == 0 or max(deg.values()) == f:
        continue
    CC = covers(V,J)
    key = min(signature(V,J,C) for C in CC)
    if key in seen:
        continue
    seen.add(key)
    if len(CC) == 1:
        totals["unique"] += 1
        C = CC[0]
        misses = {c:sum(edge(c,z) in J for z in V-C) for c in C}
        t = sum(misses.values())
        cap = t-4
        assert min(misses.values()) >= 1 and cap <= 2
        # Test all exceptional-vertex locations at the most permissive
        # k=6, m=10. A T center needs surplus >=3 off the inserted edge
        # or >=2 on it. If cap<2 there is no exceptional vertex.
        locations = ["none"] + (list(C)+["elsewhere"] if cap >= 2 else [])
        gaps = []
        for ex in locations:
            forced_T_neighbors = 10-1-int(ex != "none")
            # An ordinary c misses U, so a nonedge to another ordinary
            # T vertex cannot be repaired with all s centers in U.
            lower = max(forced_T_neighbors-2-misses[c] for c in C if c != ex)
            gaps.append(lower-cap)
        assert min(gaps) > 0
        print("unique:", key, "s =", s, "t =", t, "S cap =", cap,
              "minimum contradiction margin at m=10 =", min(gaps))
    else:
        totals["nonunique"] += 1
        common = set.intersection(*(set(C) for C in CC))
        assert common
        c = max(common, key=deg.get)
        cap = 2*f-deg[c]-4
        demands = []
        for y in V:
            if edge(c,y) not in J:
                continue
            W = [z for z in V-{c,y} if edge(c,z) not in J and edge(y,z) not in J]
            omega = omega_in_G(W,J)
            assert 1+omega < s  # v cannot complete this clique without X
            r = s-omega
            demands.append((r, r*max(0,r-2)))
        r, lower = max(demands)
        assert lower > cap
        print("nonunique:", key, "J =", sorted(J), "s =", s,
              "forced X-clique size >=", r, "b >=", lower, "b <=", cap)

print("Residual nonisomorphic cover-number-two cores:", totals)
```
