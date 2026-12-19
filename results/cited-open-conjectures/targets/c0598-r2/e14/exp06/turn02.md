```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Solver

V = tuple(combinations(range(1, 8), 3))
ix = {v: i for i, v in enumerate(V)}
F = (1 << 35) - 1
def ids(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b
def mask(it):
    return sum(1 << i for i in it)
D = [mask(j for j,w in enumerate(V) if set(v).isdisjoint(w)) for v in V]
def union(rows, s):
    out = 0
    for i in ids(s):
        out |= rows[i]
    return out

# Pure shore: a cyclic connected P6-free graph must have shortest cycle C6.
# Verify that every attached vertex gives a P6; a tree of diameter <=4
# lies in a radius-two ball.
def pathsets(rows, length):
    result = set()
    def extend(v, used, available, k):
        if k == length:
            result.add(used)
            return
        for w in ids(rows[v] & available):
            bit = 1 << w
            extend(w, used | bit, available & ~rows[v] & ~bit, k+1)
    for v in range(35):
        extend(v, 1 << v, F ^ (1 << v), 1)
    return result

base_paths = pathsets(D, 6)
# Closing an induced P5 with a common neighbour of its two endpoints.
cycles = set()
for p in pathsets(D, 5):
    ends = [i for i in ids(p) if (D[i] & p).bit_count() == 1]
    x,y = ends
    for z in ids(D[x] & D[y] & ~p):
        if (D[z] & p).bit_count() == 2:
            cycles.add(p | (1 << z))
attachments = 0
for c in cycles:
    for z in ids(union(D,c) & ~c):
        q = c | (1 << z)
        assert any((q ^ (1 << i)) in base_paths for i in ids(c))
        attachments += 1
B0 = nx.Graph()
B0.add_nodes_from(range(35))
B0.add_edges_from((i,j) for i,j in combinations(range(35),2) if D[i] >> j & 1)
assert min(map(len,nx.minimum_cycle_basis(B0))) == 6
balls = [(1<<i) | D[i] | union(D,D[i]) for i in range(35)]
assert all(nx.is_tree(B0.subgraph(list(ids(b)))) for b in balls)
print("pure shore: base P6s, C6s, checked attachments, maximum connected P6-free order:",
      len(base_paths), len(cycles), attachments, max(b.bit_count() for b in balls), flush=True)

# For safe starts, a stronger reduction than the forest-guard test:
# degree 2 in the opposite-base-edge graph gives a dominating triple
# (the vertex and its two opposite base neighbours, which have no second
# common base neighbour). For degree 1, the vertex and its unique neighbour
# leave <=3 uncovered on one shore. At most 9 OTHER opposite vertices
# fail to dominate all of those. For degree 0, two opposite vertices
# without a common base neighbour suffice as the remaining cops.
J = nx.Graph()
J.add_nodes_from(range(35))
J.add_edges_from((i,j) for i,j in combinations(range(35),2) if D[i] & D[j])
cliques = list(nx.find_cliques(J))
print("maximum family pairwise sharing a base neighbour:", max(map(len,cliques)))
assert max(map(len,cliques)) == 5
# Call the smaller shore A; the other has >=12 vertices. Thus all of A
# must have opposite base degree >=3. By turn 1 not all of B can also have
# degree >=3. Take a vertex b of B of degree 0 or 1.
a,b = ix[(1,2,3)],ix[(4,5,6)]
pool = union(D,D[a] & ~(1<<b)) & ~(1<<a)
assert pool.bit_count() == 9
small = set()
# Degree 1: fix the directed base edge ab by S7. Every other member
# of A must base-touch some vertex of N_base(a)-b, or it is a third cop.
s = pool
while True:
    small.add(s | (1<<a))
    if not s:
        break
    s = (s-1) & pool
# Degree 0: all pairs of A must have a common base neighbour.
for clique in cliques:
    for t in range(1,len(clique)+1):
        small.update(map(mask,combinations(clique,t)))
perms = [tuple(1<<ix[tuple(sorted(p[j-1] for j in v))] for v in V)
         for p in permutations(range(1,8))]
reps = []
while small:
    A = min(small)
    ai = tuple(ids(A))
    images = {sum(row[i] for i in ai) for row in perms}
    small.difference_update(images)
    reps.append(min(images))
print("smaller-shore orbit representatives by size:",
      sorted(Counter(A.bit_count() for A in reps).items()), flush=True)

lo = CardEnc.atleast(lits=list(range(1,36)),bound=23,top_id=35)
hi = CardEnc.atmost(lits=list(range(1,36)),bound=32,top_id=lo.nv)
stats = Counter()
witnesses = []
for A in sorted(reps):
    B = F ^ A
    if any((D[i] & B).bit_count() < 3 for i in ids(A)):
        continue
    stats["degree-admissible shore reps"] += 1
    E = [D[i] ^ (B if A>>i&1 else A) for i in range(35)]
    blocked = {q & B for q in pathsets(E,6)}
    with Solver(name='g4', bootstrap_with=lo.clauses + hi.clauses) as sol:
        for i in ids(A):
            sol.add_clause([i+1])
            neigh = list(ids(D[i] & B))
            for sub in combinations(neigh,len(neigh)-2):
                sol.add_clause([j+1 for j in sub])
        for q in sorted(blocked):
            sol.add_clause([-i-1 for i in ids(q)])
        if not sol.solve():
            continue
        stats["P6-free feasible shore reps before safe-start test"] += 1
        for i,j,k in combinations(range(35),3):
            cops = (1<<i)|(1<<j)|(1<<k)
            safe = F & ~(cops | E[i] | E[j] | E[k])
            if not safe & A:
                sol.add_clause([-v-1 for v in ids(cops & B)] +
                               [v+1 for v in ids(safe)])
        while sol.solve():
            model = set(sol.get_model())
            live = mask(i for i in range(35) if i+1 in model)
            comp = A & -A
            while True:
                more = union(E,comp) & live & ~comp
                if not more:
                    break
                comp |= more
            if comp == live:
                word = ''.join('A' if A>>i&1 else 'B' if live>>i&1 else '-'
                               for i in range(35))
                witnesses.append(word)
                print("connected P6-free safe-start witness:",word,flush=True)
                break
            # Every path from the always-retained root to v must leave comp.
            boundary = union(E,comp) & ~comp
            for v in ids(live & ~comp):
                sol.add_clause([-v-1] + [w+1 for w in ids(boundary)])
            stats["connectivity separations"] += 1
print("joint deletion/switch search:",dict(stats),
      "connected safe-start feasible shore reps:",len(witnesses),flush=True)
```
