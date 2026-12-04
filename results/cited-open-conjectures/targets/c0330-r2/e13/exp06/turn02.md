```python
from itertools import combinations, permutations
from collections import Counter

# Second family. A has x=0 as a center; B has x as its path endpoint.
# Test all overlaps of size 4 or 5, allowing either defect to be any edge.
def edge(u, v):
    return (min(u, v), max(u, v))

def target(C, P):
    return set(combinations(sorted(C), 2)) | {edge(c, p) for c in C for p in P} | {
        edge(p, q) for p, q in zip(P, P[1:])}

A = target(range(4), range(4, 11))
assert len(A) == 40

def configurations(r):
    for c in range(4):
        for P in combinations(range(4, 11), r-1-c):
            if P > tuple(sorted(14-v for v in P)):
                continue
            I = tuple(range(1, c+1)) + P
            for b in range(min(4, len(I))+1):
                for shared_centers in combinations(I, b):
                    J = tuple(v for v in I if v not in shared_centers)
                    if len(J) > 6:
                        continue
                    for slots in permutations(range(1, 7), len(J)):
                        new = iter(range(11, 22-r))
                        C = shared_centers + tuple(next(new) for _ in range(4-b))
                        path = dict(zip(slots, J))
                        Q = (0,) + tuple(path[p] if p in path else next(new) for p in range(1, 7))
                        yield (0,)+I, C, Q

def mask(vs):
    return sum(1 << v for v in vs)

def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m ^= v

span = Counter()
for I, C, Q in configurations(4):
    B = target(C, Q)
    t = len(A & B)
    if t < 4:
        continue
    missing_x = sum(edge(0, v) not in B for v in range(11, 18))
    # With at most two discretionary edges some A-private vertex has no
    # cross edge. Use it against each B-private nonneighbor of x that
    # has neither gained an x-edge nor gained a cross edge.
    assert missing_x > t-4 and t-4 <= 2
    span[t, missing_x] += 1
print("spanning pairs by (intact overlap edges, private x-nonneighbors):", sorted(span.items()))

rows = Counter()
examples = []
V = tuple(range(17))
pairs = tuple(combinations(V, 2))

def clique(m, size, adj):
    if size == 0:
        return True
    while m.bit_count() >= size:
        b = m & -m
        m ^= b
        if clique(m & adj[b.bit_length()-1], size-1, adj):
            return True
    return False

for I, C, Q in configurations(5):
    B = target(C, Q)
    t = len(A & B)
    rows[t, "placements"] += 1
    # In a counterexample there is no universal vertex (the s=3 theorem),
    # and delta >= 5: at degree 4 all four neighbors would be universal.
    # The sole outside vertex z needs >=5 discretionary edges.
    if t < 9:
        continue
    U = A | B
    adj = [0]*17
    for v, w in U:
        adj[v] |= 1 << w
        adj[w] |= 1 << v
    # U deliberately gives BOTH defects for free, only for this necessary
    # common-clique test. The actual number of edges outside U is <=t-4.
    holes = [e for e in pairs if e not in U]
    passed = False
    for f in [None] + (holes if t == 10 else []):
        h = t-4-int(f is not None)
        if f is not None:
            v, w = f
            adj[v] |= 1 << w
            adj[w] |= 1 << v
        rows[t, "cores"] += 1
        force = 0
        needs_triangle = []
        for u, v in holes:
            if (u,v) == f:
                continue
            common = adj[u] & adj[v]
            if clique(common, 4, adj):
                continue
            force |= (1 << u) | (1 << v)
            if force.bit_count() > h or not clique(common, 3, adj):
                break
            needs_triangle.append(common)
        else:
            rows[t, "cores_after_forcing"] += 1
            rest = tuple(bits(((1 << 17)-1) ^ force))
            good = False
            for d in range(max(force.bit_count(), 5), h+1):
                for more in combinations(rest, d-force.bit_count()):
                    link = force | mask(more)
                    if not all(clique(link & T, 3, adj) for T in needs_triangle):
                        continue
                    if not all(clique(link & adj[u], 4, adj) for u in bits(((1 << 17)-1) ^ link)):
                        continue
                    good = True
                    break
                if good:
                    break
            if good:
                rows[t, "cores_passing"] += 1
                passed = True
                if len(examples) < 3:
                    examples.append((I, C, Q, f, tuple(bits(link))))
        if f is not None:
            v, w = f
            adj[v] ^= 1 << w
            adj[w] ^= 1 << v
    rows[t, "placements_passing"] += int(passed)

print("one outside vertex: intact-overlap placement counts",
      {t:n for (t,k),n in sorted(rows.items()) if k=="placements"})
for t in (9,10):
    print("t =", t, {k:rows[t,k] for k in ("placements","cores","cores_after_forcing","cores_passing","placements_passing")})
print("relaxed passing examples:", examples)
```
