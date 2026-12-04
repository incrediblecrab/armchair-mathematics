```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

# Run the unique-cover branch. Vertices 0..6 neighbor root 7 in F;
# 8,9 are the cover vertices of F[B].
pairs5 = list(combinations(range(5), 2))
pc = {p: 1 << i for i, p in enumerate(pairs5)}
ok = bytearray(1024)
for p in permutations(range(5)):
    mask = 1023
    for u, v in zip(p, p[1:]):
        mask ^= pc[tuple(sorted((u, v)))]
    sub = mask
    while True:
        ok[sub] = 1
        if not sub:
            break
        sub = (sub - 1) & mask

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def fits(edges):
    active = 0
    for e in edges:
        active |= e
    if active.bit_count() > 5:
        return False
    code = 0
    for e in edges:
        u = e & -e
        v = e ^ u
        code |= pc[((active & (u-1)).bit_count(),
                    (active & (v-1)).bit_count())]
    return bool(ok[code])

def exact(adj):
    n = len(adj)
    full = (1 << n) - 1
    m = sum(x.bit_count() for x in adj) // 2
    loss = [7 - x.bit_count() for x in adj]
    order = sorted(range(n), key=loss.__getitem__)
    found, repairs = [], {}

    def visit(start, left, budget, R):
        if left:
            for j in range(start, n-left+1):
                u = order[j]
                if left * loss[u] > budget:
                    break
                cost = loss[u] + (adj[u] & R).bit_count()
                if cost <= budget:
                    visit(j+1, left-1, budget-cost, R | (1 << u))
            return
        S = full ^ R
        edges = []
        todo = S
        while todo:
            u = todo & -todo
            todo ^= u
            nb = adj[u.bit_length()-1] & todo
            while nb:
                v = nb & -nb
                nb ^= v
                edges.append(u | v)
        assert len(edges) == 7-budget
        if not found and fits(edges):
            found.append(R)
        for i, e in enumerate(edges):
            if e not in repairs and fits(edges[:i] + edges[i+1:]):
                repairs[e] = R

    # A repair leaves at most six edges; before deletion it leaves at
    # most seven. The exact cost of R is sum(7-d(v)) + e(F[R]).
    visit(0, 5, 42-m, 0)
    if not found and len(repairs) == m:
        witness = {}
        for e, R in repairs.items():
            S = full ^ R
            active = [u for u in bits(S)
                      if adj[u] & S & ~(e if e & (1 << u) else 0)]
            pathset = (active + [u for u in bits(S) if u not in active])[:5]
            path = next(p for p in permutations(pathset)
                        if all(not (adj[u] >> v & 1) or (1 << u | 1 << v) == e
                               for u, v in zip(p, p[1:])))
            witness[tuple(bits(e))] = (tuple(bits(R)), path)
        print("SURVIVOR: n, F-edges, edge -> (omitted, host path)",
              n, sorted(witness), witness, flush=True)
    return bool(found), len(repairs)

def core_data(H):
    active = [u for u in H if H.degree(u)]
    K = H.subgraph(active)
    aut = list(nx.algorithms.isomorphism.GraphMatcher(K,K).isomorphisms_iter())
    masks = [sum(1 << u for u in sel)
             for r in range(len(active)+1) for sel in combinations(active,r)]
    images = [{x:sum(1 << f[u] for u in bits(x)) for x in masks} for f in aut]
    seen, ans = {}, []
    double = sum(1 << u for u in active if H.degree(u) >= 2)
    for a,b in product(sorted(masks), repeat=2):
        if (a,b) in seen or a & b & ~double:
            continue
        orb = {(f[a], f[b]) for f in images}
        rep = min(orb)
        for x in orb:
            seen[x] = rep
        ans.append(rep)
    return [(a,b, (a,b) <= seen[b,a]) for a,b in ans]

def add(adj,u,v):
    adj[u] |= 1 << v
    adj[v] |= 1 << u

cores = defaultdict(list)
for H in nx.graph_atlas_g():
    if len(H) == 7 and H.number_of_edges() <= 4:
        cores[H.number_of_edges()].append((H,core_data(H)))

counts, maxrep, withtarget, allpass = Counter(), defaultdict(lambda:-1), Counter(), Counter()
templates = Counter()
for h in (0,1):
    for p,l,t in product(range(8),repeat=3):
        s = p+l+t
        if p < l or s < 4 or max(p,l)+t+h > 7:
            continue
        BE = ([(8,9)] if h else [])
        BE += [(8,10+i) for i in range(p)]
        BE += [(9,10+p+i) for i in range(l)]
        BE += [(u,10+p+l+i) for i in range(t) for u in (8,9)]
        if sum(all(u in C or v in C for u,v in BE)
               for C in combinations(range(8,10+s),2)) != 1:
            continue
        b = len(BE)
        for q, group in cores.items():
            if b+min(2*q,14-b-h)-q < 10:
                continue
            templates[q] += 1
            for H, cross in group:
                base = [0]*(10+s)
                for u,v in combinations(range(8),2):
                    if not H.has_edge(u,v):
                        add(base,u,v)
                for u,v in BE:
                    add(base,u,v)
                for a,c,canonical_swap in cross:
                    if p == l and not canonical_swap:
                        continue
                    da,dc = a.bit_count(),c.bit_count()
                    m = 28-q+b+da+dc
                    if m < 38 or da+p+t+h > 7 or dc+l+t+h > 7:
                        continue
                    adj = base[:]
                    for u in bits(a):
                        add(adj,u,8)
                    for u in bits(c):
                        add(adj,u,9)
                    assert all(1 <= x.bit_count() <= 7 for x in adj)
                    has,r = exact(adj)
                    counts[m] += 1
                    withtarget[m] += has
                    allpass[m] += (r == m)
                    if not has:
                        maxrep[m] = max(maxrep[m],r)
print("unique-cover rooted representatives; m, tested, already contain target, "
      "max repaired if target-free, pass all repairs")
for m in sorted(counts):
    print(m, counts[m], withtarget[m], maxrep[m], allpass[m])
```
