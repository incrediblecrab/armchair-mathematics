```python
from itertools import combinations, permutations, product, chain
from collections import Counter
from functools import lru_cache

# Independent order-7 enumeration, retaining near misses instead of
# imposing minimality. Root 0 is the sole (3,3) vertex. Mader's two
# four-vertex lower bounds force the other vertices into these two triples.
A = (1, 2, 3)  # low out, high in
B = (4, 5, 6)  # high out, low in
L, M = (0,) + A, (0,) + B
V = tuple(range(7))
cross = {(u,v): 0 for u in V for v in V if u != v}
avoid = allcuts = 0
nc = 0
for S in combinations(V, 2):
    live = [i for i in V if i not in S]
    for k in range(1, len(live)):
        for X in combinations(live, k):
            bit = 1 << nc
            nc += 1
            allcuts |= bit
            if 0 not in S:
                avoid |= bit
            for u in X:
                for v in live:
                    if v not in X:
                        cross[u,v] |= bit
assert nc == 630

def covered(edges):
    m = 0
    for e in edges:
        m |= cross[e]
    return m

def masks(edges, n):
    return [sum(1 << v for u,v in edges if u == i) for i in range(n)]

def forest(edges):
    parent = list(V)
    def rep(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for u,v in edges:
        i,j = rep(u),rep(v)
        if i == j:
            return False
        parent[i] = j
    return True

heavy = []
for k in range(3, 6):
    for H in combinations(product(B,A), k):
        tails = tuple(sum(u == i for u,v in H) for i in B)
        heads = tuple(sum(v == i for u,v in H) for i in A)
        if min(tails + heads) == 0 or not forest(H):
            continue
        priv = tuple(cross[e] & ~covered(h for h in H if h != e) for e in H)
        heavy.append((tails, heads, H, covered(H), priv))

@lru_cache(None)
def heavy_options(outneed, inneed):
    return [(H,c,p) for t,h,H,c,p in heavy
            if all(x >= y for x,y in zip(t,outneed))
            and all(x >= y for x,y in zip(h,inneed))]

@lru_cache(None)
def completions(which, need):
    groups = ([[(i,j) for j in A if i != j] for i in L] if which == "rows"
              else [[(i,j) for i in B if i != j] for j in M])
    if any(k < 0 or k > len(g) for k,g in zip(need,groups)):
        return []
    result = []
    for pieces in product(*(combinations(g,k) for k,g in zip(need,groups))):
        edges = tuple(chain.from_iterable(pieces))
        missing = (tuple(4-sum(v == i for u,v in edges) for i in A)
                   if which == "rows" else
                   tuple(4-sum(u == i for u,v in edges) for i in B))
        result.append((edges,covered(edges),missing))
    return result

perms = [(0,) + a + b for a in permutations(A) for b in permutations(B)]
lowpairs = [(u,v) for u in L for v in M if u != v]
seen = set()
degree_valid = Counter()
hist = Counter()
best = exemplar = None

# q = |L -> M| is at least 3: each A vertex has at most two targets in A.
# h >= q: B emits at least 12 arcs, of which exactly 12-q go to M.
# h <= 5 is necessary for minimality by the six-vertex heavy forest bound.
for q in range(3, 6):
    for Q in combinations(lowpairs, q):
        if frozenset(Q) in seen:
            continue
        orbit = {frozenset((p[u],p[v]) for u,v in Q) for p in perms}
        seen.update(orbit)
        weight = len(orbit)
        rows = completions("rows", tuple(3-sum(u == i for u,v in Q) for i in L))
        cols = completions("cols", tuple(3-sum(v == i for u,v in Q) for i in M))
        cq = covered(Q)
        for P,cp,inneed in rows:
            for T,ct,outneed in cols:
                uncovered = allcuts & ~(cq | cp | ct)
                for H,ch,priv in heavy_options(outneed,inneed):
                    degree_valid[q] += weight
                    if uncovered & ~ch:
                        continue
                    w = [p & uncovered for p in priv]
                    bad = sum(x == 0 for x in w)
                    badlift = sum(x & avoid == 0 for x in w)
                    hist[len(H),bad,badlift] += weight
                    key = (bad,badlift,-len(H))
                    if best is None or key < best:
                        best = key
                        exemplar = masks(Q + P + T + H, 7)
    print("q, degree-valid labeled graphs:", q,degree_valid[q],flush=True)

print("fixed A,B; (heavy arcs, redundant heavy arcs, heavy arcs without "
      "root-avoiding witness) -> number strongly 3-connected:",
      sorted(hist.items()),flush=True)
assert hist and all(bad > 0 for h,bad,badlift in hist)

def audit(rows):
    n = len(rows)
    full = (1 << n)-1
    rev = [sum(1 << u for u in range(n) if rows[u] >> v & 1) for v in range(n)]
    deg = [(rev[i].bit_count(),rows[i].bit_count()) for i in range(n)]
    def reach(adj,u,live,skip=-1):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            todo ^= b
            a = b.bit_length()-1
            new = adj[a] & live & ~seen
            if a == u and skip >= 0:
                new &= ~(1 << skip)
            seen |= new
            todo |= new
        return seen
    W = {(u,v):[] for u in range(n) for v in range(n) if rows[u] >> v & 1}
    good = total = 0
    for d in range(3):
        for S in combinations(range(n),d):
            s = sum(1 << i for i in S)
            live = full ^ s
            a = (live & -live).bit_length()-1
            good += reach(rows,a,live) == live == reach(rev,a,live)
            total += 1
            for u,v in W:
                if u not in S and v not in S:
                    x = reach(rows,u,live,v)
                    if not x >> v & 1:
                        W[u,v].append((s,x))
    return (good,total),deg,W

sc,deg,W = audit(exemplar)
H = [e for e in W if deg[e[0]][1] > 3 and deg[e[1]][0] > 3]
assert sc == (29,29) and deg.count((3,3)) == 1
assert best == (sum(not W[e] for e in H),
                sum(not any(s & 1 == 0 for s,x in W[e]) for e in H),-len(H))
print("nearest forest-admissible order-7 graph (not a gadget):",
      exemplar,"degrees (in,out):",deg,"strong checks:",sc,
      "heavy certificates, preferring root-avoiding (None means redundant):",
      {e:min(W[e],key=lambda t:(t[0]&1,t[0]),default=None) for e in H},flush=True)

I = [u for u in range(1,7) if exemplar[u] & 1]
O = [v for v in range(1,7) if exemplar[0] >> v & 1]
D = [(exemplar[u] >> 1) << (6*b) for b in range(2) for u in range(1,7)]
for b in range(2):
    for u,v in zip(I,O):
        D[6*b+u-1] |= 1 << (6*(1-b)+v-1)
sc,deg,W = audit(D)
print("label-order splice of near miss: outmasks:",D,"strong checks:",sc,
      "(3,3) count:",deg.count((3,3)),"redundant arcs:",
      sorted(e for e in W if not W[e]),flush=True)
```
