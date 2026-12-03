```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

# Exhaustive reduction before enumeration:
# Translate a nonempty fiber to contain 0. Its weight-two supports are
# pairwise intersecting, hence form a star or a triangle. Any singleton
# support must meet every weight-two support. Thus a fiber is a subset of
# a radius-one ball, a full 2-face, or a full even tetrahedron on 3 axes.
# Its unordered differences e_i+e_j form a clique on an axis set L, with
# constant multiplicity w=1 (ball subset) or w=2 (face/tetrahedron).
#
# Form the d-by-(2^r-1) incidence matrix X of these axis sets. Constancy
# of common-neighbor counts at e_i+e_j says G=X diag(w) X^T has constant
# off-diagonal lambda. Every diagonal is >= lambda. If all were greater,
# G=lambda*J+positive diagonal would have rank d, impossible since d>3.
# For a row with diagonal lambda, every column containing this row contains
# all rows (compare its diagonal with each off-diagonal). Those full columns
# exhaust lambda, so every remaining column has size <=1.
#
# Consequently a fiber is empty, a singleton, an axis edge, all d leaves
# of a ball, or a full ball. An axis edge contributes two common neighbors
# at its own cube generator only. Full fibers contribute uniformly, and
# there are fewer than d fibers, so uniform a_1 excludes every axis edge.
# The surviving nonempty types are S=singleton, L=all leaves, B=full ball.
# Independent quotient lifts center the first r fibers at zero. For r=2,
# GL(2,2) permutes all three labels, and the remaining center is determined
# up to coordinate permutation by its weight h.

def templates(d, r):
    for n in range(r, 1 << r):
        for nonempty in combinations_with_replacement("SLB", n):
            types = ("L",) + nonempty + ("-",) * ((1 << r) - 1 - n)
            for h in range(d + 1 if n == 3 else 1):
                yield types, h

def positions(kind, center, units):
    if kind == "-":
        return ()
    return ((center,) if kind in "SB" else ()) + (
        tuple(center ^ e for e in units) if kind in "LB" else ()
    )

def orbit_bfs(d, r, types, h):
    # The stabilizer S_h x S_(d-h) is transitive on each (q,p,s):
    # q is the quotient label; p,s are weights inside/outside the support
    # of the third center. Each arc below carries its actual vertex count.
    z = (0, 0, 0)
    dist, rows, todo = {z: 0}, {}, deque([z])
    while todo:
        v = todo.popleft()
        q, p, s = v
        row = Counter()
        for a, kind in enumerate(types):
            if kind == "-":
                continue
            t = h - p if a == 3 else p
            b = q ^ a
            if kind in "SB":
                row[b, t, s] += 1
            if kind in "LB":
                if t:
                    row[b, t-1, s] += t
                if t < h:
                    row[b, t+1, s] += h-t
                if s:
                    row[b, t, s-1] += s
                if s < d-h:
                    row[b, t, s+1] += d-h-s
        rows[v] = row
        for u in row:
            if u not in dist:
                dist[u] = dist[v] + 1
                todo.append(u)
    assert len(dist) == (1 << r) * (h+1) * (d-h+1)
    assert all(l == p+s for (q,p,s), l in dist.items() if q == 0)
    return dist, rows

def exact_scores(b, a, c):
    d, k = len(b)-1, b[0]
    def characteristic(x):
        f, g = 1, x-a[0]
        for j in range(1, d+1):
            f, g = g, (x-a[j])*g-b[j-1]*c[j]*f
        return g
    # Every binary Cayley eigenvalue is a sum of k signs.
    roots = [x for x in range(k, -k-1, -2) if characteristic(x) == 0]
    assert len(roots) == d+1 and roots[0] == k
    theta = roots[1]
    u = [Fraction(1), Fraction(theta,k)]
    for j in range(1,d):
        u.append(((theta-a[j])*u[j]-c[j]*u[j-1])/b[j])
    assert (theta-a[d])*u[d] == c[d]*u[d-1]
    R = {i: i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1,d+1)}
    return theta, u, R

totals = defaultdict(Counter)
failures = defaultdict(Counter)
deepest = {}
realized = []
for r in (1, 2):
    for d in range(5, 19):
        units = tuple(1 << i for i in range(d))
        count = Counter()
        for types, h in templates(d, r):
            count["templates"] += 1
            H = (1 << h)-1
            T = [positions(kind, H if q == 3 else 0, units)
                 for q, kind in enumerate(types)]
            if r == 2 and T[3]:
                xy = {x ^ y for x in T[1] for y in T[2]}
                if any((v ^ z).bit_count() > 3 for v in xy for z in T[3]):
                    continue
            count["triple_ok"] += 1
            G = {x | (q << d) for q, f in enumerate(T) for x in f}
            def common(x):
                return sum((x ^ g) in G for g in G)
            c2cube = {common(e ^ f) for e,f in combinations(units,2)}
            assert len(c2cube) == 1
            if len({common(g) for g in G}) != 1:
                continue
            count["a1_ok"] += 1
            dist, rows = orbit_bfs(d,r,types,h)
            if max(dist.values()) != d:
                continue
            count["diam_ok"] += 1
            profiles = [dict() for _ in range(d+1)]
            for v, row in rows.items():
                j = dist[v]
                shell = Counter()
                for w, mult in row.items():
                    shell[dist[w]-j] += mult
                sig = (shell[-1], shell[0], shell[1])
                assert sum(sig) == len(G)
                profiles[j].setdefault(sig, v)
            bad = next((j for j,P in enumerate(profiles) if len(P) != 1), None)
            if bad is not None:
                failures[r][bad] += 1
                if r not in deepest or bad > deepest[r][0]:
                    deepest[r] = (bad, d, types, h, list(profiles[bad].items())[:2])
                continue
            count["DR"] += 1
            c,a,b = map(list, zip(*(next(iter(P)) for P in profiles)))
            theta,u,R = exact_scores(b,a,c)
            wins = [i for i in R if i <= d-2 and R[i] > max(R[d-1],R[d])]
            below = all(R[i] < min(R[d-1],R[d]) for i in R if i <= d-2)
            realized.append((r,d,types,h,b[:-1],c[1:],theta,
                             {i:str(x) for i,x in R.items()},wins,below))
        totals[r].update(count)
        print("r,d =",r,d,"counts =",*[count[s] for s in
              ("templates","triple_ok","a1_ok","diam_ok","DR")])
print("Columns: templates, triple bound, uniform generator common count, diameter d, DR")
for r in (1,2):
    print("r =",r,"totals",dict(totals[r]),"first bad shell",dict(sorted(failures[r].items())))
    print("deepest rejection (shell,d,types,h,[(c,a,b):orbit witnesses])",deepest.get(r))
print("DR realizations:",len(realized))
for result in realized:
    print(result)
```
