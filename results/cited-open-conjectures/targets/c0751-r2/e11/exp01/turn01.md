```python
from collections import Counter
from itertools import combinations
from math import gcd

def prim(*v):
    g = gcd(*v)
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x // g for x in v)

def rot(p):
    i, j = p
    return -i-j, i

def Q(p):
    i, j = p
    return i*i + i*j + j*j

def m(S, u):
    a, b, d = u
    return len({a*i + b*j + d*z for i, j, z in S})

# Homogeneous center (X/D,Y/D) -> normal; its levels are
# D*Q(p-center) minus the common constant D*Q(center).
def normal(X, Y, D):
    return prim(-2*X-Y, -X-2*Y, D)

board = {(i,j) for i in range(-5,6) for j in range(-5,6)
         if 0 < max(abs(i), abs(j), abs(i+j)) <= 5}
orbits = sorted({tuple(sorted((p, rot(p), rot(rot(p))))) for p in board})
assert len(board) == 90 and len(orbits) == 30
assert all(len(set(o)) == 3 and len(set(map(Q,o))) == 1 for o in orbits)

# Bisectors are stored as primitive a*x+b*y=c.
line, horiz = {}, {}
for p, q in combinations(sorted(board), 2):
    dx, dy = q[0]-p[0], q[1]-p[1]
    line[p,q] = line[q,p] = prim(2*dx+dy, dx+2*dy, Q(q)-Q(p))
    horiz[p,q] = horiz[q,p] = prim(dy, -dx, 0)

lines = set(line.values())
# By Cramer's rule, each coordinate of a finite intersection is
# bounded by 2*M*C: the integer determinant has absolute value >= 1.
M = max(max(abs(a),abs(b)) for a,b,c in lines)
C = max(abs(c) for a,b,c in lines)
T = 2*M*C + 1
generic = {(a,b,c): normal(c-b*T, a*T, a) if a else normal(b*T, c, b)
           for a,b,c in lines}

def intersections(B):
    U = set()
    for (a,b,c),(e,f,g) in combinations(B,2):
        D = a*f-b*e
        if D:
            U.add(normal(c*f-b*g, a*g-c*e, D))
    return U

radius_counts, excluded = Counter(), Counter()
stages, axis_types, odd_m, best = Counter(), Counter(), Counter(), {}
winners = []

for I in combinations(range(30),4):
    reps = tuple(orbits[k][0] for k in I)
    A = tuple(p for k in I for p in orbits[k])
    S = tuple((i,j,Q((i,j))) for i,j in A)
    r = len({Q(p) for p in reps})
    radius_counts[r] += 1
    assert m(S,(0,0,1)) == r
    if r % 2:
        excluded[r,"vertical",r] += 1
        continue

    pairs = list(combinations(A,2))
    B = Counter(line[pq] for pq in pairs)
    odd = [L for L,k in B.items() if k % 2]
    single = sum(k == 1 for k in B.values())
    if r == 4:
        stages["four radii"] += 1
        axes_ok = not any(c == 0 for a,b,c in odd)
        if axes_ok:
            stages["origin bisectors even"] += 1
            axis_types[tuple(sorted(k for (a,b,c),k in B.items() if c == 0))] += 1
        H = sorted({horiz[pq] for pq in pairs})
        h_ok = all(m(S,u) % 2 == 0 for u in H)
        stages["horizontal alone even"] += int(h_ok)
        stages["origin and horizontal even"] += int(axes_ok and h_ok)
        stages["all generic bisectors even"] += int(not odd)
        stages["all generic bisectors and horizontal even"] += int(not odd and h_ok)

    if odd:
        L = min(odd, key=lambda l: (B[l],l))
        u = generic[L]
        n = m(S,u)
        assert n == 12-B[L] and n % 2 == 1
        excluded[r,"generic bisector",n] += 1
        if r == 4:
            odd_m[n] += 1
            for label in (["all four-radius masks", "origin sieve survivors"]
                          if axes_ok else ["all four-radius masks"]):
                record = (len(odd), single, reps, L, u, n)
                if label not in best or record < best[label]:
                    best[label] = record
        continue

    H = sorted({horiz[pq] for pq in pairs})
    hcounts = Counter(m(S,u) for u in H)
    if any(n % 2 for n in hcounts):
        excluded[r,"horizontal",min(n for n in hcounts if n % 2)] += 1
        continue
    vertex_counts = Counter(m(S,u) for u in intersections(B))
    if any(n % 2 for n in vertex_counts):
        excluded[r,"intersection",min(n for n in vertex_counts if n % 2)] += 1
        continue
    winners.append((reps, {"off arrangement":12,
                           "generic bisector m histogram":dict(Counter(12-k for k in B.values())),
                           "intersection m histogram":dict(vertex_counts),
                           "horizontal secant-normal m histogram":dict(hcounts),
                           "other horizontal":12}))

assert sum(radius_counts.values()) == 27405 == sum(excluded.values()) + len(winners)
print("Masks by number of radii:", sorted(radius_counts.items()))
print("Four-radius sieve pass counts:", dict(stages))
print("Passing origin multiplicity patterns:", sorted(axis_types.items()))
print("Verified odd witnesses (radius count, type, m):", sorted(excluded.items()))
print("Closest generic-bisector failures (odd lines, singleton lines, reps, line, u, m):", best)
print("All-even candidates and complete counts:", winners)
```
