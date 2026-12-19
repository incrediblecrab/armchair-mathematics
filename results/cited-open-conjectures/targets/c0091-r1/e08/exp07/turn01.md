```python
from collections import Counter
from itertools import combinations, permutations
from random import Random
from time import monotonic
from pysat.solvers import Minisat22

# A cell's triangles are numbered 0 (south side) and 1 (north side).
# Each edge records both its dual ends and the primal ends of the side crossed.
def grid(w, h, mask):
    def P(x, y):
        return (x % w, y % h)
    def V(x, y, t):
        return 2 * ((y % h) * w + x % w) + t
    def F(x, y):
        return int(P(x, y) in mask)
    edges, faces, hx, hy = [], {}, [], []
    def add(u, v, a, b, sx, sy, on_x, on_y):
        e = len(edges)
        edges.append((u, v, sx, sy))
        for p in (a, b):
            faces.setdefault(p, []).append(e)
        if on_x:
            hx.append(e)
        if on_y:
            hy.append(e)
    for y in range(h):
        for x in range(w):
            f = F(x, y)
            a, b = ((P(x+1,y), P(x,y+1)) if f else (P(x,y), P(x+1,y+1)))
            add(V(x,y,0), V(x,y,1), a, b, 0, 0, y == 0, x == 0)
            add(V(x,y,f), V(x+1,y,1-F(x+1,y)), P(x+1,y), P(x+1,y+1),
                x == w-1, 0, y == 0, False)
            add(V(x,y,1), V(x,y+1,0), P(x,y+1), P(x+1,y+1),
                0, y == h-1, False, x == 0)
    n = 2*w*h
    adj = [[] for _ in range(n)]
    for e, (u,v,_,_) in enumerate(edges):
        adj[u].append((v,e))
        adj[v].append((u,e))
    assert len(edges) == 3*w*h and len(faces) == w*h
    assert all(len({v for v,e in ns}) == 3 and all(v != u for v,e in ns)
               for u,ns in enumerate(adj))
    seen, stack = {0}, [0]
    while stack:
        for v,_ in adj[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    assert len(seen) == n
    # Check that the designated cycles really are cycles on the dual.
    for cycle in [*faces.values(), hx, hy]:
        deg = Counter(i for e in cycle for i in edges[e][:2])
        assert all(d == 2 for d in deg.values())
    pent = [set(es) for es in faces.values() if len(es) == 5]
    touches = sum(bool(a & b) for a,b in combinations(pent,2))
    return adj, edges, faces, hx, hy, touches

def xor_sum(values):
    s = 0
    for v in values:
        s ^= v
    return s

# Cut the torus at both seams. A closed labelling is a potential on the
# universal cover, with the two deck translations adding px and py.
def solve(g, px, py):
    adj, edges, faces, hx, hy, _ = g
    n = len(adj)
    shift = [(px if sx else 0) ^ (py if sy else 0) for _,_,sx,sy in edges]
    def atom(u,k):
        return 4*u+k+1
    bad = [(k,k,k) for k in range(4)] + list(permutations(range(4),3))
    with Minisat22() as s:
        s.add_clause([atom(0,0)])  # translate the potential
        for u in range(n):
            s.add_clause([atom(u,k) for k in range(4)])
            for j,k in combinations(range(4),2):
                s.add_clause([-atom(u,j),-atom(u,k)])
        for e,(u,v,_,_) in enumerate(edges):
            for k in range(4):
                s.add_clause([-atom(u,k),-atom(v,k^shift[e])])
        for ns in adj:
            for ks in bad:
                s.add_clause([-atom(v,k^shift[e]) for (v,e),k in zip(ns,ks)])
        s.conf_budget(30000)
        ans = s.solve_limited()
        if ans is not True:
            return ("U" if ans is False else "?"), None
        pos = set(i for i in s.get_model() if i > 0)
        c = [next(k for k in range(4) if atom(u,k) in pos) for u in range(n)]
    lab = [c[u]^c[v]^shift[e] for e,(u,v,_,_) in enumerate(edges)]
    assert 0 not in lab
    assert all(len({lab[e] for _,e in ns}) == 2 for ns in adj)
    assert all(xor_sum(lab[e] for e in es) == 0 for es in faces.values())
    assert (xor_sum(lab[e] for e in hx), xor_sum(lab[e] for e in hy)) == (px,py)
    if px == py == 0:
        assert all(c[u] != c[v] for u,v,_,_ in edges)
        assert all(len({c[v] for v,e in ns}) == 2 for ns in adj)
    return "S", "".join(map(str,c))

orbits = [(0,0),(1,0),(0,1),(1,1),(1,2)]
def profile(g):
    out = [solve(g,*p) for p in orbits]
    return "".join(a for a,c in out), out[0][1]

start = monotonic()
seed = {(0,0),(1,2)}
g = grid(5,5,seed)
print("seed: face lengths", sorted(Counter(map(len,g[2].values())).items()),
      "adjacent pentagon pairs", g[-1], "orbit order", orbits,
      "profile and zero-period potential", profile(g), flush=True)

def batch(w,h,masks):
    counts, tested, skipped = Counter(), 0, 0
    for mask in masks:
        g = grid(w,h,mask)
        if not g[-1]:
            skipped += 1
            continue
        sig,c = profile(g)
        tested += 1
        counts[sig] += 1
        if sig[0] != "S":
            print("ZERO-PERIOD FOLLOWUP", w,h,sorted(mask),sig,flush=True)
        if monotonic()-start > 235:
            break
    print((w,h), "tested", tested, "discarded (no adjacent pentagons)", skipped,
          "profiles", sorted(counts.items()), flush=True)

# Exhaust all two-flip displacements on the seed torus, before random masks.
batch(5,5,({(0,0),(x,y)} for y in range(5) for x in range(5) if (x,y)!=(0,0)))
rng = Random(410205)
for w,h in [(4,4),(4,5),(5,5),(5,6),(5,7),(7,7)]:
    if monotonic()-start > 235:
        break
    cells = [(x,y) for y in range(h) for x in range(w)]
    batch(w,h,(set(rng.sample(cells,k)) for _ in range(4)
               for k in (3,len(cells)//3,len(cells)//2)))
```
