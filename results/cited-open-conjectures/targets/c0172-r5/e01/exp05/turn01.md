```python
from functools import lru_cache
from itertools import combinations, product
from collections import defaultdict
from pysat.solvers import Minisat22

@lru_cache(None)
def triangulations(lo, hi):
    if hi <= lo + 1:
        return ((),)
    return tuple(L + R + ((lo, mid, hi),)
                 for mid in range(lo + 1, hi)
                 for L in triangulations(lo, mid)
                 for R in triangulations(mid, hi))

D = triangulations(0, 5)
assert len(D) == 14
H = ("h", 0)
C = range(4)

# Sector i has cap hexagon (u_{2i-1},u_{2i},u_{2i+1},q_{i+1},a_i,q_i).
# s_i is on the outer boundary, with neighbors b_i,a_i,b_{i+1}.
# x_i is inserted in the bounded face (b_i,q_i,a_i).
def sector(i, j, d, collar):
    U,M,V,R,A,Q = rim = (("u",i),("m",i),("u",j),("q",j),("a",i),("q",i))
    faces = [(H,U,M),(H,M,V)] + [tuple(rim[t] for t in f) for f in D[d]]
    markable = tuple(faces)
    if collar:
        B,E,S,X = ("b",i),("b",j),("s",i),("x",i)
        faces += [(B,Q,X),(Q,A,X),(A,B,X),(A,B,S),(A,S,E),(A,E,R)]
    adj = defaultdict(set)
    for f in faces:
        for v,w in combinations(f,2):
            adj[v].add(w)
            adj[w].add(v)
    return adj, markable

# Symbolic transfer: for each port appearance and for the hub, introduce
# a four-bit local neighbor mask. Opposite sides of a seam share colors.
# Test the union of the incident masks, all within ONE solver assignment.
def test(word, *, collar=True, strong=False, pinned=None, open_block=False):
    n = len(word)
    clauses, ids = [], {}
    def var(key):
        if key not in ids:
            ids[key] = len(ids) + 1
        return ids[key]
    def col(v,c):
        return var(("col",v,c))
    full = defaultdict(set)
    parts = defaultdict(list)
    proper_edges = set()
    for i,d in enumerate(word):
        j = i+1 if open_block else (i+1)%n
        adj,faces = sector(i,j,d,collar)
        if strong:
            for f in faces:
                proper_edges.update(tuple(sorted(e)) for e in combinations(f,2))
        for v,nb in adj.items():
            full[v].update(nb)
            if v == H or v[0] in ("u","q","b"):
                mask = [var(("seen",i,v,c)) for c in C]
                for c,z in enumerate(mask):
                    terms = [col(w,c) for w in sorted(nb)]
                    clauses.append([-z]+terms)
                    clauses.extend([z,-t] for t in terms)
                parts[v].append(mask)
    for v,nb in full.items():
        vs = [col(v,c) for c in C]
        clauses.append(vs)
        clauses.extend([-p,-q] for p,q in combinations(vs,2))
        # Even the open-block endpoints must see three colors inside the block.
        target = 3 if open_block else min(3,len(nb))
        for allowed in combinations(C,target-1):
            outside = [c for c in C if c not in allowed]
            clauses.append([m[c] for m in parts[v] for c in outside] if v in parts
                           else [col(w,c) for w in sorted(nb) for c in outside])
    for v,w in proper_edges:
        clauses.extend([-col(v,c),-col(w,c)] for c in C)
    pins = {H:0, **(pinned or {})}
    assert pins.keys() <= full.keys()
    clauses.extend([col(v,c)] for v,c in pins.items())
    with Minisat22(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        pos = set(solver.get_model())
    paint = {v:next(c for c in C if col(v,c) in pos) for v in full}
    assert all(len({paint[w] for w in nb}) >=
               (3 if open_block else min(3,len(nb))) for v,nb in full.items())
    assert all(paint[v]!=paint[w] for v,w in proper_edges)
    assert all(paint[v]==c for v,c in pins.items())
    return paint

def necklaces(n):
    for w in product(range(14),repeat=n):
        if all(w <= w[i:]+w[:i] for i in range(1,n)):
            yield w

print("diagonal letters (triangles in cyclic hexagon coordinates):", D, flush=True)
for n in (3,5,7):
    words = necklaces(3) if n==3 else sorted(set(
        tuple(([a,b]*(n//2)+[a])) for a in range(14) for b in range(14)))
    total = strong_yes = 0
    failed = []
    for w in words:
        total += 1
        if test(w,strong=True) is not None:
            strong_yes += 1
        else:
            failed.append(w)
    print("closed",n,"tested",total,"simultaneous witnesses for all cap face-mark subsets",
          strong_yes,"first failures of stronger test",failed[:4],flush=True)

n = 5
pins = {**{("q",i):1 for i in range(n)}, **{("a",i):2 for i in range(n)}}
for d in range(14):
    w = (d,)*n
    cap = test(w,collar=False,pinned=pins)
    if cap is None:
        continue
    fixed = test(w,pinned=cap)
    free = test(w,strong=True)
    print("fixed-list comparison",w,"cap coloring exists",True,
          "extends",fixed is not None,"free strong coloring exists",free is not None)
    for label,model,rows in [("cap",cap,"umqa"),("full",free,"umqabsx")]:
        if model is not None:
            print(label,{r:''.join(str(model[r,i]) for i in range(n)) for r in rows})
    break

for b in (3,0,1):
    good = 0
    bad = []
    pins = {(r,i):c for i in (0,2) for r,c in zip("uqb",(1,2,b))}
    for w in product(range(14),repeat=2):
        if test(w,strong=True,pinned=pins,open_block=True) is not None:
            good += 1
        else:
            bad.append(w)
    print("two-sector returning blocks, both endpoints independently satisfied",
          (1,2,b),good,"of 196; first misses",bad[:5],flush=True)
```
