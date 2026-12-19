```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import pickle
import tempfile
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="heavy10-"))
pc = int.bit_count

# H has seven Y rows and five X columns. Canonicalize over all column
# permutations; sorting the rows quotients out all row permutations.
relabel = [
    tuple(sum(1 << p[j] for j in range(5) if m >> j & 1) for m in range(32))
    for p in permutations(range(5))
]

def canonical(rows):
    key = min(tuple(sorted(t[r] for r in rows)) for t in relabel)
    return tuple(sorted(key, key=lambda r: (pc(r), r)))

oriented = defaultdict(list)
for n in range(1, 12):
    trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for tree in trees:
        color = nx.bipartite.color(tree)
        for side in (0, 1):
            X = [v for v in tree if color[v] == side]
            Y = [v for v in tree if color[v] != side]
            if len(X) <= 5 and len(Y) <= 7:
                rows = tuple(sum(1 << j for j, x in enumerate(X) if tree.has_edge(y, x))
                             for y in Y)
                oriented[n].append((len(X), rows))

forests = set()
for n in range(1, 7):
    for x1, a in oriented[n]:
        for x2, b in oriented[12 - n]:
            if x1 + x2 == 5:
                forests.add(canonical(a + tuple(r << x1 for r in b)))
assert all(len(h) == 7 and sum(map(pc, h)) == 10 for h in forests)

# F pairs low row i with low column i for i=0,1,2. Permuting these
# three pairs, or the two unmatched low X rows, does not move H.
m3 = [m for m in range(32) if pc(m) == 3]
m4 = [m for m in range(32) if pc(m) == 4]
P = []
groups = [defaultdict(int) for _ in range(32)]
col_ok = [[0] * 6 for _ in range(5)]
for a in combinations_with_replacement(m3, 3):
    for b in combinations_with_replacement(m4, 2):
        rows = a + b
        U = [sum(1 << i for i, r in enumerate(rows) if not r & J)
             for J in range(32)]
        if any(pc(U[J]) + pc(J) > 5 for J in range(1, 32)):
            continue  # Hall: no perfect matching in P
        bit = 1 << len(P)
        P.append(rows)
        for J in range(1, 32):
            groups[J][pc(U[J]), pc(U[J] & 7)] |= bit
        for j in range(5):
            d = 5 - pc(U[1 << j])
            for lower in range(d + 1):
                col_ok[j][lower] |= bit

# For fixed heavy rows I, compute exactly which shapes of W can be
# zero on I in Q. A shape (a,b) selects a matched and b unmatched
# Y columns. Max-flow/min-cut reduces feasibility to the inequalities
# for all subsets T of heavy rows. Column demands sum to row demands.
@lru_cache(None)
def q_tables(qdeg):
    assert sum(qdeg) == 25
    demand = [sum(qdeg[i] for i in range(7) if T >> i & 1) for T in range(128)]
    shapes, caps = [], []
    for I in range(128):
        cuts = defaultdict(int)
        for T in range(1, 128):
            key = pc(T), pc(T & ~I)
            cuts[key] = max(cuts[key], demand[T])
        valid = []
        for a in range(4):
            for b in range(5):
                if all(d <= (3-a)*min(3,t) + a*min(3,z)
                            + (4-b)*min(4,t) + b*min(4,z)
                       for (t,z), d in cuts.items()):
                    valid.append((a,b))
        shapes.append(tuple(valid))
        caps.append(tuple(max((a+b for a,b in valid if a <= 3-conflict),
                              default=-100) for conflict in range(4)))
    return tuple(shapes), tuple(caps)

@lru_cache(None)
def eligible(i_size, J, caps):
    bits = 0
    for (u_size, conflict), g in groups[J].items():
        if i_size + pc(J) + u_size + caps[conflict] >= 10:
            bits |= g
    return bits

stats = Counter()
survivors = []
profiles = Counter()
for H in sorted(forests):
    stats["forest classes"] += 1
    qdeg = tuple(5 - pc(r) for r in H)
    if min(qdeg) < 1:
        continue  # a zero row cannot have a Q matching
    pool = (1 << len(P)) - 1
    for j in range(5):
        hdeg = sum(r >> j & 1 for r in H)
        pool &= col_ok[j][max(0, 5-hdeg)]
    if not pool:
        continue
    shapes, caps = q_tables(qdeg)
    if (0,0) not in shapes[0]:
        continue
    stats["degree-feasible H with P matching"] += 1
    stats["degree-feasible (H,P)"] += pc(pool)
    edges = [(i,j) for i,r in enumerate(H) for j in range(5) if r >> j & 1]
    possible = dict.fromkeys(edges, 0)
    for I in range(1, 128):
        seen = repeated = 0
        owner = {}
        for i,r in enumerate(H):
            if I >> i & 1:
                repeated |= seen & r
                seen |= r
                for j in range(5):
                    if r >> j & 1:
                        owner[j] = i
        missing = 31 ^ seen
        unique = seen & ~repeated
        while unique:
            head = unique & -unique
            unique ^= head
            j = head.bit_length()-1
            e = owner[j], j
            extra = missing
            while True:
                # Exactly e lies in H[I,J].
                possible[e] |= eligible(pc(I), head | extra, caps[I])
                if not extra:
                    break
                extra = (extra-1) & missing
    if all(pool & z for z in possible.values()):
        stats["H with ten individually feasible arcs"] += 1
    common = pool
    for z in possible.values():
        common &= z
    if common:
        stats["H surviving with shared P"] += 1
        stats["(H,P) surviving, Q not yet shared"] += pc(common)
        profiles[tuple(sorted(map(pc,H), reverse=True))] += 1
        survivors.append((H, common))

tables = {tuple(5-pc(r) for r in H): q_tables(tuple(5-pc(r) for r in H))[0]
          for H, _ in survivors}
with (work / "screen.pkl").open("xb") as f:
    pickle.dump((P, survivors, tables), f)
print("Canonical P matrices with perfect matchings:", len(P))
for key in ("forest classes", "degree-feasible H with P matching",
            "degree-feasible (H,P)", "H with ten individually feasible arcs",
            "H surviving with shared P", "(H,P) surviving, Q not yet shared"):
    print(key, stats[key])
print("Surviving H by heavy outdegree profile:", sorted(profiles.items()))
print("Shared-Q solver input:", work / "screen.pkl")
```
