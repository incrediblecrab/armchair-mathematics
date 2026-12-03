```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb

# A is the C5 found in turn 1; each of the five independent z_i
# is complete to A and has a two-element footprint F_i in H.
# Count ordered footprint assignments on labelled H without visiting
# all 78^5 individually. Introduce new labels in first-appearance order.
cases = Counter()
def footprints(F, used, weight):
    if len(F) == 5:
        disjoint = any(not (s & t) for s, t in combinations(F, 2))
        cases["disjoint pair" if disjoint else "pairwise intersecting"] += weight
        return
    for i, j in combinations(range(used), 2):
        footprints(F + [(1 << i) | (1 << j)], used, weight)
    for i in range(used):
        footprints(F + [(1 << i) | (1 << used)], used + 1,
                   weight * (13 - used))
    footprints(F + [3 << used], used + 2, weight * comb(13 - used, 2))
footprints([], 0, 1)
assert sum(cases.values()) == comb(13, 2)**5
print("Labelled, ordered footprint assignments before internal degree tests:", cases)

# Pairwise intersecting: fix two cops at the endpoints a,b of F_0.
# They guard all five z_i. If the robber starts in A, the third cop
# walks to z_0, which dominates A. Otherwise let K be the robber's
# component of H-{a,b}. By connectivity one endpoint, say a, sees K.
# The robber is confined to a component L of K-N(a), since neither
# a,b nor any z_i can be crossed. Some q in K adjacent to a sees L.
# It dominates L: a mixed edge rs in L would induce g,z_0,a,q,r,s.
# The third cop walks to q. Thus no completion survives this guard pair.

# Disjoint: write F_i={a,b}, F_j={c,d} and U=F_i union F_j.
# For x in F_i and K a component of H-U, x is uniform on K:
# a mixed edge rs gives the induced P6 z_j,g,z_i,x,r,s.
# Interchange i,j for x in F_j. Thus every K is a module of H.
# Contract each K to one representative; U is a vertex cover of size 4.
#
# A two-cop win on the quotient lifts: use representatives until projected
# capture. If robber and cop occupy the same module, that cop guards all
# exits while the other walks to an exterior neighbor complete to it.
# This also allows merging independent vertices with equal neighborhoods.
#
# Check the remaining vertex-cover-four lemma by exact enumeration.
# If an independent vertex sees >=3 cover vertices, a guard there
# leaves a graph with vertex cover <=1, hence only trees. Otherwise
# remove independent leaves (reattaching leaves preserves a two-cop
# win, by projection to the parent) and merge independent twins.
# There is then at most one independent vertex per pair in U.
# Enumerate all 2^6 choices of cover edges x 2^6 choices of pair vertices.
P = list(combinations(range(4), 2))
def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def connected(N):
    reached = frontier = 1
    while frontier:
        q = 0
        for v in bits(frontier):
            q |= N[v]
        frontier = q & ~reached
        reached |= frontier
    return reached == (1 << len(N)) - 1

def safe_fixed_point(N, k):
    n = len(N)
    C = list(combinations_with_replacement(range(n), k))
    idx = {c:i for i,c in enumerate(C)}
    W = []
    moves = []
    for c in C:
        covered = 0
        for x in c:
            covered |= N[x]
        W.append(((1 << n) - 1) & ~covered)
        if k == 1:
            moves.append([idx[(x,)] for x in bits(N[c[0]])])
        else:
            moves.append({idx[tuple(sorted((x,y)))] for x in bits(N[c[0]])
                          for y in bits(N[c[1]])})
    # W[C] is the safe robber set before the cops' move. Use closed
    # neighborhoods for both players and allow repeated cop positions.
    while True:
        reply = []
        for mask in W:
            pre = 0
            for r in bits(mask):
                pre |= N[r]
            reply.append(pre)
        new = []
        for w, row in zip(W, moves):
            for d in row:
                w &= reply[d]
                if not w:
                    break
            new.append(w)
        if new == W:
            return W
        W = new

stats = Counter()
for edges in range(64):
    for pairs in range(64):
        n = 4 + pairs.bit_count()
        N = [1 << x for x in range(n)]
        def edge(x, y):
            N[x] |= 1 << y
            N[y] |= 1 << x
        nxt = 4
        for p,(x,y) in enumerate(P):
            if edges >> p & 1:
                edge(x, y)
            if pairs >> p & 1:
                edge(x, nxt)
                edge(y, nxt)
                nxt += 1
        if not connected(N):
            continue
        if not all(safe_fixed_point(N, 1)):
            stats[1] += 1
        elif not all(safe_fixed_point(N, 2)):
            stats[2] += 1
        else:
            raise AssertionError(("two-cop-resistant quotient", edges, pairs, N))
print("Connected reduced labelled templates by exact cop number:", sorted(stats.items()))
print("Disjoint case: two cops win on H alone, so the guard at g can stay.")
print("Pairwise-intersecting case: endpoints of F_0 are winning fixed guards.")
```
