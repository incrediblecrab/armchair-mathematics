```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

# In a critical-arc cut let the two shores contain (i,a) high/low
# rows and (j,b) high/low columns. Only the critical cell crosses.
shapes = set()
for i, j, a, b in product(range(1, 9), range(1, 9), range(7), range(7)):
    if i + a + j + b != 12:
        continue
    # Each selected high copy has augmented degree five. Only the
    # distinguished row and column can use the crossing cell.
    if 5 > 14-j-b+(i == 1) or 5 > 14-i-a+(j == 1):
        continue
    for u, v in product(range(2), repeat=2):
        # u,v indicate inclusion of the two ends of the low-low cell.
        if not (0 <= a-u <= 5 and 0 <= b-v <= 5) or u*v:
            continue
        if a and a+3 > 8-j+u:
            continue
        if b and b+3 > 8-i+v:
            continue
        shapes.add((i, j, a, b))

ij = sorted({(i, j) for i, j, a, b in shapes})
print("necessary shore shapes:", len(shapes), "high-copy projections:", ij)
print("both low shores nonempty:", sum(a*b > 0 for i,j,a,b in shapes))

# Purely numerical local obstruction: distinct heavy arcs at a head
# have disjoint positive shores; at a tail, disjoint negative shores.
mi, mj = min(i for i,j in ij), min(j for i,j in ij)
local = {(dt, dh) for dt, dh in product(range(1, 9), repeat=2)
         if any(i+(dh-1)*mi <= 8 and j+(dt-1)*mj <= 8 for i,j in ij)}
print("possible (heavy degree of tail copy, heavy degree of head copy):",
      sorted(local))

lengths = (3, 5, 9)
G = nx.Graph()
paths, first = [], 2
for length in lengths:
    path = [0, *range(first, first+length-1), 1]
    first += length-1
    nx.add_path(G, path)
    paths.append(path)
color = nx.bipartite.color(G)
rr = sorted(x for x in G if color[x] == color[0])
cc = sorted(set(G)-set(rr))
K = {}
for p, path in enumerate(paths):
    for t, (x, y) in enumerate(zip(path, path[1:])):
        if x not in rr:
            x, y = y, x
        K[p,t] = rr.index(x), cc.index(y)
edges = set(K.values())
assert len(edges) == 17 and len(rr) == len(cc) == 8

# Exhaust the theta's possible unique-crossing high cells, even
# allowing the mixed blocks and the diagonal to vary with the arc.
possible = set()
for i,j in ij:
    for I in combinations(range(8), i):
        for J in combinations(range(8), j):
            cross = [(r,c) for r,c in edges if r in I and c in J]
            if len(cross) == 1:
                possible.add(cross[0])
print("theta individually witnessable cells (necessary screen):", sorted(possible))

marks = []
for m in combinations(K, 2):
    (r,c),(s,d) = map(K.get, m)
    if r == s or c == d:
        continue
    H = nx.Graph()
    H.add_nodes_from(range(16))
    H.add_edges_from((x,8+y) for x,y in edges-{(r,c),(s,d)})
    if nx.is_tree(H):
        marks.append(m)
def internal(m):
    return all(0 < t < lengths[p]-1 for p,t in m)
def orbit(m):
    return min(m, tuple(sorted((p,lengths[p]-1-t) for p,t in m)))
reps = sorted({orbit(m) for m in marks}, key=lambda m: (not internal(m),m))
print("theta tree marks: labelled, up to converse, internal labelled, internal up to converse:",
      len(marks), len(reps), sum(map(internal,marks)), sum(map(internal,reps)))

# Every marked K, including those with pendant trees, is obtained
# by restoring two disjoint nonedges of one of these balanced trees.
# A local failure in the tree excludes ALL its restorations at once.
trees = Counter()
for H in nx.nonisomorphic_trees(16):
    trees["all"] += 1
    side = nx.bipartite.color(H)
    if sum(side.values()) != 8:
        continue
    trees["balanced"] += 1
    delta = max(dict(H.degree()).values())
    trees["balanced_Delta_"+str(delta)] += 1
    if all((H.degree(x), H.degree(y)) in local
           for x in H if side[x] for y in H[x]):
        trees["passed"] += 1
print("all-tree screen (up to converse):", sorted(trees.items()),
      "surviving trees:", trees["passed"], flush=True)

# Check nonvacuity for every theta mark orbit with a common augmented
# matrix encoding, then verify the resulting digraphs by reachability.
n, full = 14, (1 << 14)-1
var = lambda r,c: 1+14*r+c
pool = IDPool(start_from=197)
cnf = []
for r,c in product(range(14), repeat=2):
    if (r < 8) == (c < 8):
        on = (r,c) in edges or (r,c) == (8,8)
        cnf.append([var(r,c) if on else -var(r,c)])
for v in range(14):
    for line in ([var(v,c) for c in range(14)], [var(r,v) for r in range(14)]):
        cnf.extend(CardEnc.equals(line, bound=5 if v<8 else 4, vpool=pool).clauses)
subsets = [sum(1<<s for s in S) for k in range(3) for S in combinations(range(14),k)]
def reach(D, start, banned):
    seen = todo = 1 << start
    while todo:
        bit = todo & -todo
        todo ^= bit
        new = D[bit.bit_length()-1] & ~(seen | banned)
        seen |= new
        todo |= new
    return seen

def direct(M, diag):
    D = [sum(1<<v for v in range(n) if v != r and M[r] >> diag[v] & 1)
         for r in range(n)]
    pairs = Counter((sum(row>>v & 1 for row in D), D[v].bit_count()) for v in range(n))
    assert pairs == {(3,4):6, (4,3):6, (4,4):2}
    for S in subsets:
        root = ((full ^ S) & -(full ^ S)).bit_length()-1
        assert reach(D,root,S) == full ^ S
        assert all(reach(D,v,S) >> root & 1 for v in range(n) if not S>>v & 1)
    witnesses, removable = {}, []
    for u in range(n):
        for v in range(n):
            if not (D[u] >> v & 1):
                continue
            D[u] ^= 1<<v
            for S in subsets:
                if not S & ((1<<u)|(1<<v)) and not (reach(D,u,S) >> v & 1):
                    witnesses[u,v] = S
                    break
            else:
                removable.append((u,v))
            D[u] ^= 1<<v
    assert len(witnesses)+len(removable) == 50
    return len(witnesses),len(removable),tuple(D),removable[0] if removable else None

def expansion_cut(M):
    unions = [0]*(1<<n)
    for A in range(1,1<<n):
        bit = A & -A
        N = unions[A^bit] | M[bit.bit_length()-1]
        unions[A] = N
        if N.bit_count() < min(n,A.bit_count()+3):
            return [var(r,c) for r in range(n) if A>>r & 1
                    for c in range(n) if not N>>c & 1]
    return None

out = Counter()
with Solver(name="g3", bootstrap_with=cnf) as sat:
    for m in reps:
        fixed = dict(K[e] for e in m)
        R, C = sorted(set(range(8))-set(fixed)), sorted(set(range(8))-set(fixed.values()))
        found = False
        for r0,c0 in product(R,C):
            diag = dict(fixed)
            diag.update(zip([r0]+[r for r in R if r!=r0], range(8,14)))
            diag.update(zip(range(8,14), [c0]+[c for c in C if c!=c0]))
            assumptions = [var(r,c) for r,c in diag.items()]
            while sat.solve(assumptions=assumptions):
                model = set(sat.get_model())
                M = [sum(1<<c for c in range(n) if var(r,c) in model) for r in range(n)]
                cut = expansion_cut(M)
                if cut is not None:
                    sat.add_clause(cut)
                    continue
                crit,rem,D,e = direct(M,diag)
                out[internal(m),crit,rem] += 1
                if sum(out.values()) == 1:
                    print("first strong sample: marks, adjacency row masks, removable arc:",
                          m,D,e, flush=True)
                found = True
                break
            if found:
                break
        if not found:
            out[internal(m),"no expanding completion"] += 1
print("theta orbit census (internal, critical, removable), one direct check per strong orbit:",
      dict(out), "vertex-deletion sets per check:", len(subsets))
```
