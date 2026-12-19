```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import numpy as np

# Distinct equivariant signatures certify nonisomorphism. A collision can
# only lower the count; require the full known census at every order.
def signatures(batch):
    a = np.asarray(batch, dtype=np.uint64)
    n = a.shape[1]
    p = 5*a + np.eye(n, dtype=np.uint64)
    for _ in range(4):
        p = p @ p
    z = (p ^ (p >> 27)) * np.uint64(0x9e3779b97f4a7c15)
    z ^= z >> 31
    t = (z @ z) ^ p
    r = np.sort(t, axis=2)
    order = np.lexsort(np.moveaxis(r, 2, 0), axis=-1)
    return r[np.arange(len(batch))[:, None], order]

def catalogue():
    cat = {4: [np.ones((4,4), np.uint8) - np.eye(4, dtype=np.uint8)]}
    for n, expected in [(6,2), (8,5), (10,19), (12,85), (14,509), (16,4060)]:
        reps = {}
        for d in (2,4,6):
            i = n-d
            for g in cat.get(i, []):
                edges = [(u,v) for u,v in combinations(range(i),2) if g[u,v]]
                base = np.zeros((n,n), np.uint8)
                base[:i,:i] = g
                batch = []
                def add(remove, insert):
                    h = base.copy()
                    for u,v in remove:
                        h[u,v] = h[v,u] = 0
                    for u,v in insert:
                        h[u,v] = h[v,u] = 1
                    batch.append(h)
                if d == 2:
                    for (a,b),(c,e) in combinations(edges,2):
                        add([(a,b),(c,e)], [(a,i),(b,i),(c,i+1),(e,i+1),(i,i+1)])
                else:
                    diamond = [(i,i+1),(i,i+2),(i+1,i+2),(i+1,i+3),(i+2,i+3)]
                    for a,b in edges:
                        extra = ([(a,i),(b,i+3)] if d == 4 else
                                 [(a,i+5),(b,i+5),(i+5,i+4),(i+4,i),(i+4,i+3)])
                        add([(a,b)], diamond + extra)
                for h, key in zip(batch, signatures(batch)):
                    reps.setdefault(key.tobytes(), h)
        print("census", n, len(reps), "expected", expected, flush=True)
        assert len(reps) == expected, "Incomplete census; do not infer an exclusion."
        cat[n] = list(reps.values())
    return cat[16]

graphs = catalogue()
F = 65535
V = [tuple(i for i in range(16) if m & (1<<i)) for m in range(65536)]
Slist = [0] + [1<<i for i in range(16)] + [(1<<i)|(1<<j) for i,j in combinations(range(16),2)]
assert len(Slist) == 137
# Fix 0 in B and count each completion together with its labeled reverse.
Bs = [m for m in range(1,65536,2) if m.bit_count()==8]
sides = np.array([[(m>>i)&1 for i in range(16)] for m in Bs], dtype=np.uint8)

def reach(g, live, u):
    seen = todo = 1<<u
    while todo:
        b = todo & -todo
        todo ^= b
        new = g[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def cuts(g):
    # All ordered unions of components versus their nonempty complements.
    out = []
    for s in Slist:
        live = rem = F ^ s
        cc = []
        while rem:
            c = reach(g, rem, (rem & -rem).bit_length()-1)
            cc.append(c)
            rem ^= c
        if len(cc)>1:
            unions = [0]
            for c in cc:
                unions += [x|c for x in unions]
            out.extend((u, live^u) for u in unions[1:-1])
    return out

def replay(g, match):
    d = g.copy()
    for u,v in match:
        assert not (d[u] & (1<<v))
        d[u] |= 1<<v
    indeg = [sum((r>>v)&1 for r in d) for v in range(16)]
    degrees = [(indeg[u], d[u].bit_count()) for u in range(16)]
    assert Counter(degrees)=={(3,4):8,(4,3):8}
    for s in Slist:
        live = F^s
        assert all(reach(d,live,u)==live for u in V[live])
    witnesses = []
    for u,row in enumerate(d):
        for v in V[row]:
            h = d.copy()
            h[u] ^= 1<<v
            for s in Slist:
                if s & ((1<<u)|(1<<v)):
                    continue
                U = reach(h,F^s,u)
                if U & (1<<v):
                    continue
                W = F ^ (s|U)
                assert [(x,y) for x in V[U] for y in V[d[x]&W]] == [(u,v)]
                witnesses.append((u,v,s,U))
                break
            else:
                raise AssertionError(("removable",u,v))
    assert len(witnesses)==56
    print("HIT: labels 0..15, bit j denotes vertex j; base rows",g,
          "added arcs",match,"directed rows",d,"(in,out)",degrees,
          "strong deletions",len(Slist),"witnesses (tail,head,S-mask,U-mask)",
          witnesses,flush=True)

st = {q:Counter() for q in (4,6)}
hist = {q:Counter() for q in (4,6)}
base_counts = Counter()
first_hit = set()

def search(mat):
    g = [sum(1<<int(v) for v in np.flatnonzero(row)) for row in mat]
    C = cuts(g)
    base_counts["processed"] += 1
    if not C:
        return
    base_counts["has_separator"] += 1
    eligible = [0]*16
    for U,W in C:
        for u in V[U]:
            eligible[u] |= W
    @lru_cache(None)
    def pairable(m):
        if not m:
            return True
        u = min(V[m], key=lambda x:(eligible[x]&m).bit_count())
        return any(pairable(m ^ (1<<u) ^ (1<<v)) for v in V[eligible[u]&m])
    possible = pairable(F)
    pairable.cache_clear()
    if not possible:
        return
    base_counts["eligible_perfect_matching"] += 1
    if len(C)<8:
        return
    cover = [[0]*16 for _ in range(16)]
    for j,(U,W) in enumerate(C):
        b = 1<<j
        for u in V[U]:
            for v in V[W]:
                cover[u][v] |= b
    full = (1<<len(C))-1
    edges = [(u,v) for u in range(16) for v in V[g[u]] if u<v]
    eu,ev = zip(*edges)
    qs = np.sum(sides[:,list(eu)] != sides[:,list(ev)],axis=1)
    old_cache = {}
    def old_critical(u,v,match):
        if (u,v) not in old_cache:
            h = g.copy()
            h[u] ^= 1<<v
            h[v] ^= 1<<u
            # The restored v->u is backward on precisely these test cuts.
            old_cache[u,v] = [(U,W) for U,W in cuts(h) if U&(1<<u) and W&(1<<v)]
        return any(not any((U&(1<<x)) and (W&(1<<y)) for x,y in match)
                   for U,W in old_cache[u,v])

    for idx in np.flatnonzero((qs==4)|(qs==6)):
        q = int(qs[idx])
        B = Bs[int(idx)]
        A = F^B
        stats = st[q]
        stats["balanced_cuts_on_eligible_bases"] += 2
        old = [(u,v) for u in V[B] for v in V[g[u]&A]]
        em = [(1<<u)|(1<<v) for u,v in old]
        if not any((a|b|c).bit_count()==6 for a,b,c in combinations(em,3)):
            continue
        parent = list(range(16))
        def root(u):
            while parent[u]!=u:
                u = parent[u]
            return u
        for u,v in old:
            a,b = root(u),root(v)
            if a==b:
                break
            parent[a] = b
        else:
            rows = sorted(V[B], key=lambda u:(eligible[u]&A).bit_count())
            opts = [eligible[u]&A for u in rows]
            @lru_cache(None)
            def hall(used):
                i = used.bit_count()
                return i==8 or any(hall(used|(1<<v)) for v in V[opts[i]&~used])
            ok = hall(0)
            hall.cache_clear()
            if not ok:
                continue
            stats["cuts_after_old_matching_forest_and_partner_Hall"] += 2
            choices = [[(v,cover[u][v]) for v in V[o]] for u,o in zip(rows,opts)]
            suffix = [0]*9
            for i in reversed(range(8)):
                suffix[i] = suffix[i+1]
                for _,c in choices[i]:
                    suffix[i] |= c
            if suffix[0]!=full:
                continue
            stats["cuts_with_every_direction_coverable"] += 2
            chosen = []
            def dfs(i,used,covered,private):
                if covered|suffix[i] != full:
                    return
                stats["max_private_partial_depth"] = max(stats["max_private_partial_depth"],i)
                if i==8:
                    # Each base cut is crossed, and every chosen arc has a
                    # cut crossed by no other chosen arc, in this same D.
                    stats["strong_all_eight_critical"] += 2
                    match = list(zip(rows,chosen))
                    k = sum(old_critical(u,v,match) for u,v in old)
                    hist[q][k] += 2
                    if k==q and q not in first_hit:
                        replay(g,match)
                        first_hit.add(q)
                    return
                u = rows[i]
                a = root(u)
                for v,c in choices[i]:
                    if used&(1<<v) or not (c & ~covered):
                        continue
                    b = root(v)
                    if a==b:
                        continue
                    p = tuple(x & ~c for x in private)
                    if 0 in p:
                        continue
                    parent[a] = b
                    chosen.append(v)
                    dfs(i+1,used|(1<<v),covered|c,p+(c & ~covered,))
                    chosen.pop()
                    parent[a] = a
            dfs(0,0,0,())

for j,g in enumerate(graphs,1):
    search(g)
    if j%500==0:
        print("progress",j,dict(base_counts),{q:st[q]["strong_all_eight_critical"] for q in st},flush=True)
print("FINAL bases",dict(base_counts))
for q in (4,6):
    assert sum(hist[q].values())==st[q]["strong_all_eight_critical"]
    print("q",q,dict(st[q]),"strong with eight critical",st[q]["strong_all_eight_critical"],
          "old-critical histogram",sorted(hist[q].items()),"hits",hist[q][q])
```
