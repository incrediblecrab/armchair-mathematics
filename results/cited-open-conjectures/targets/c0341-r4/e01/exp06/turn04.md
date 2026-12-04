```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import networkx as nx
from pysat.solvers import Cadical195

# Seek an inductive certificate for arbitrarily many asymmetric annuli at
# k=2. A boundary type records all six actual 2-sets up to palette relabeling.
P = tuple(sum(1 << i for i in t) for t in combinations(range(5), 2))
D = {s: [t for t in P if not (s & t)] for s in P}
rings = []
def draw(seq):
    if len(seq) == 6:
        if not (seq[-1] & seq[0]):
            rings.append(tuple(seq))
    else:
        for x in D[seq[-1]] if seq else P:
            draw(seq+[x])
draw([])
actions = [{m: sum(1 << p[i] for i in range(5) if m >> i & 1) for m in P}
           for p in permutations(range(5))]
typ = {}
reps = []
for r in sorted(rings):
    if r not in typ:
        j = len(reps)
        reps.append(r)
        for act in actions:
            typ[tuple(act[m] for m in r)] = j
assert len(typ) == len(rings) == 990
collapsed = {j for j,r in enumerate(reps) if r[0] == r[2] == r[4]}
print("labeled colorings, palette orbits, outer U=2 orbits:",
      len(rings),len(reps),sorted(collapsed),flush=True)

# Four exhaustive length classes: 1,2,3,free (>=4). No path in the
# free class can lie on a cycle of odd length <7 in a simple skeleton.
def tile(which):
    if which == -1:
        paths = [(6,i) for i in range(6)]
        fixed = [(i,(i+1)%6) for i in range(6)]
    else:
        paths = [(i,6+i) for i in range(6)]
        paths += [(i,6+(i+d)%6) for i in range(which,6,2) for d in (-1,1)]
        fixed = [(z+i,z+(i+1)%6) for i in range(6) for z in (0,6)]
    G = nx.Graph()
    G.add_edges_from(paths+fixed)
    assert nx.check_planarity(G)[0] and len(G.edges) == len(paths)+len(fixed)
    idx = {tuple(sorted(uv)):j for j,uv in enumerate(paths)}
    cnf = {(-var(e,a),-var(e,b)) for e in range(len(paths))
           for a,b in combinations((1,2,3),2)}
    def walk(seq):
        for v in G[seq[-1]]:
            if v == seq[0] and len(seq) >= 3 and seq[1] < seq[-1]:
                es = [idx.get(tuple(sorted(uv)),-1) for uv in
                      zip(seq,seq[1:]+seq[:1])]
                movable = sorted(e for e in es if e >= 0)
                for ls in product((1,2,3),repeat=len(movable)):
                    size = len(seq)-len(movable)+sum(ls)
                    if size in (3,5):
                        cnf.add(tuple(-var(e,l) for e,l in zip(movable,ls)))
            elif len(seq) < 5 and v > seq[0] and v not in seq:
                walk(seq+[v])
    for u in G:
        walk([u])
    return paths,tuple(sorted(cnf))

def var(e,l):
    return 3*e+l
tiles = {w:tile(w) for w in (-1,0,1)}
@lru_cache(None)
def fail(e,x):
    return tuple(var(e,l) for l in (1,2,3) if not
                 (x <= l//2 if l%2 else x >= 2-l//2))

@lru_cache(None)
def blocks(which,j):
    paths,_ = tiles[which]
    out = reps[j]
    if which == -1:
        return [(-1,tuple(v for e in range(6)
                          for v in fail(e,(h & out[e]).bit_count()))) for h in P]
    return [(typ[inn],tuple(v for e,(i,b) in enumerate(paths)
                           for v in fail(e,(inn[i] & out[b-6]).bit_count())))
            for inn in rings]

def bad_tile(which,j,allowed):
    paths,cnf = tiles[which]
    with Cadical195(bootstrap_with=cnf) as s:
        for inner,cl in blocks(which,j):
            if which == -1 or inner in allowed:
                s.add_clause(cl)
        if not s.solve():
            return None
        m = set(s.get_model())
        return tuple(next((l for l in (1,2,3) if var(e,l) in m),5)
                     for e in range(len(paths)))

S = set(range(len(reps)))
hub_bad = {}
for j in sorted(S):
    w = bad_tile(-1,j,S)
    if w is not None:
        hub_bad[j] = w
S -= hub_bad.keys()
print("universally extendable through hub:",len(S),"eliminated:",hub_bad,flush=True)
for stage in range(len(reps)+1):
    lost = {}
    for j in sorted(S):
        for parity in (0,1):
            w = bad_tile(parity,j,S)
            if w is not None:
                lost[j] = (parity,w)
                break
    print("annulus round",stage+1,"input",len(S),"eliminated",sorted(lost),
          "remaining U=2 types",sorted((S-lost.keys()) & collapsed),flush=True)
    for j in sorted(lost.keys() & collapsed):
        print("local failure of invariant (not a graph obstruction)",j,lost[j],flush=True)
    if not lost:
        break
    S -= lost.keys()
print("fixed point profiles (hex masks clockwise)",[(j,reps[j]) for j in sorted(S)],
      "U=2 representatives",[(j,reps[j]) for j in sorted(S & collapsed)],flush=True)
```
