```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# Independent check of the first-cap UNSAT, without SAT. For a fixed
# private pattern and a proposed witness cut, test the largest completion
# allowed by that cut. Connectivity and lower degree bounds are monotone.
V = range(15)
F = (0, 2, 4)
P = (6, 7, 8)
edges = set()
def octa(parts):
    for a, b in combinations(parts, 2):
        edges.update(tuple(sorted((x, y))) for x in a for y in b)
octa([(0, 1), (2, 3), (4, 5)])
for i, face in enumerate([F, (0, 3, 5), (1, 2, 5)]):
    octa([(f, 6 + 3*i + t) for t, f in enumerate(face)])

arcs = sorted((x, y) for a, b in edges for x, y in ((a, b), (b, a)))
ALL = (1 << 15) - 1
FULL = (1 << len(arcs)) - 1
def bits(b):
    while b:
        p = b & -b
        yield p.bit_length() - 1
        b ^= p
def mask(js):
    return sum(1 << j for j in js)

out = [mask(j for j, (x, y) in enumerate(arcs) if x == v) for v in V]
inc = [mask(j for j, (x, y) in enumerate(arcs) if y == v) for v in V]
nb = [mask(arcs[j][1] for j in bits(out[v])) for v in V]
cap = mask(j for j, (x, y) in enumerate(arcs) if x in P or y in P)
internal = mask(j for j, (x, y) in enumerate(arcs) if x in P and y in P)
facearcs = [j for j, (x, y) in enumerate(arcs) if x in F and y in F]
extdeg = {f: len(set(bits(nb[f])) - set(P) - set(F)) for f in F}
deletions = [mask(s) for k in range(3) for s in combinations(V, k)]
assert (len(arcs), cap.bit_count(), len(facearcs), len(deletions)) == (78, 18, 6, 121)

@lru_cache(None)
def strong3(A):
    adj, rev = [0]*15, [0]*15
    for j in bits(A):
        x, y = arcs[j]
        adj[x] |= 1 << y
        rev[y] |= 1 << x
    for S in deletions:
        live = ALL ^ S
        for g in (adj, rev):
            todo = seen = live & -live
            while todo:
                p = todo & -todo
                new = g[p.bit_length()-1] & live & ~seen
                todo = (todo ^ p) | new
                seen |= new
            if seen != live:
                return False
    return True

# Generate all relevant host crossing masks for heavy arcs. In D-e
# every vertex must still have both degrees >=3, even those outside cap 0.
sub = np.arange(1 << 15, dtype=np.int32)
pc = np.array([a.bit_count() for a in range(1 << 15)], dtype=np.uint8)
tail = np.array([1 << x for x, y in arcs], dtype=np.int32)[:, None]
head = np.array([1 << y for x, y in arcs], dtype=np.int32)[:, None]
crossings = set()
for S in deletions:
    if S.bit_count() != 2:
        continue
    U = sub[(sub & S) == 0]
    W = ALL ^ S ^ U
    good = (U != 0) & (W != 0)
    for v in bits(ALL ^ S):
        opp = np.where((U & (1 << v)) != 0, W, U)
        good &= pc[opp & nb[v]] <= nb[v].bit_count() - 3
    hit = ((U[good] & tail) != 0) & ((W[good] & head) != 0)
    for row in np.packbits(hit.T, axis=1, bitorder="little"):
        crossings.add(int.from_bytes(row.tobytes(), "little"))

opts = {j: [] for j in bits(cap)}
for C in sorted(crossings, key=lambda a: (a.bit_count(), a)):
    for j in bits(cap & C):
        T = C ^ (1 << j)
        if not any(t & T == t for t in opts[j]):
            opts[j].append(T)

def can_be_heavy_and_critical(B, j):
    x, y = arcs[j]
    assert (B >> j) & 1
    for T in opts[j]:
        if T & B:
            continue
        A = (B | (FULL ^ cap)) & ~T
        if min((A & out[x]).bit_count(), (A & inc[y]).bit_count()) >= 4 and strong3(A):
            return True
    return False

# At most three omissions: each consumes the budget of at least one
# private vertex. Here B specifies all 18 cap-incident bits exactly.
patterns = []
for k in range(4):
    for omitted in combinations(bits(cap), k):
        T = mask(omitted)
        if all((T & (out[v] | inc[v])).bit_count() <= 1 for v in P):
            patterns.append(cap ^ T)
print("locally degree-compatible labeled private patterns:", len(patterns))
def internal_ok(B):
    for j in bits(B & internal):
        x, y = arcs[j]
        if min((B & out[x]).bit_count(), (B & inc[y]).bit_count()) == 4:
            if not can_be_heavy_and_critical(B, j):
                return False
    return True

patterns = [B for B in patterns if internal_ok(B)]
print("after private-to-private criticality screen:", len(patterns))
patterns = [B for B in patterns if strong3(B | (FULL ^ cap))]
print("also extendible to strong 3-connectivity:", len(patterns))
print("exterior neighbor capacities at face vertices:", extdeg)

totals = Counter()
for B in patterns:
    low = set()
    tested = possible = 0
    for j in bits(B & ~internal):
        x, y = arcs[j]
        if x in P and (B & out[x]).bit_count() == 4:
            gate_side = (y, "in")
        elif y in P and (B & inc[y]).bit_count() == 4:
            gate_side = (x, "out")
        else:
            continue
        tested += 1
        if can_be_heavy_and_critical(B, j):
            possible += 1
        else:
            low.add(gate_side)

    # After deleting the other two face vertices, f must have at least
    # one incoming and one outgoing exterior contact. Allow their counts
    # to be independent at each f; this only relaxes the search.
    relaxed = strict = 0
    forced_at_4 = set()
    for k in range(7):
        for selected in combinations(facearcs, k):
            local = B | mask(selected)
            degrees = {}
            for f in F:
                pairs = set()
                for a in range(1, extdeg[f] + 1):
                    for b in range(1, extdeg[f] + 1):
                        do = (local & out[f]).bit_count() + a
                        di = (local & inc[f]).bit_count() + b
                        if min(do, di) < 3:
                            continue
                        if ((f, "in") in low and di != 3) or ((f, "out") in low and do != 3):
                            continue
                        pairs.add((do, di))
                degrees[f] = pairs
            if all(degrees.values()):
                relaxed += 1
                forced_at_4.update(degrees[4])
                if all(pairs - {(3, 3)} for pairs in degrees.values()):
                    strict += 1
    print("omitted", [arcs[j] for j in bits(cap ^ B)],
          "attachment heavy witnesses possible/tested", (possible, tested),
          "forced low gate sides", sorted(low),
          "compatible face patterns allowing/forbidding (3,3)", (relaxed, strict),
          "possible (out,in) at vertex 4", sorted(forced_at_4))
    totals.update(tested=tested, possible=possible, face_patterns=64,
                  relaxed=relaxed, strict=strict)
print("totals:", dict(totals))
```
