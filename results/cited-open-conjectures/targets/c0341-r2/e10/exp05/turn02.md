```python
from itertools import product, permutations, combinations
from collections import Counter, defaultdict
from heapq import heappush, heappop

# Can the same six-block quotients actually be colored at the target ratio?
# First try C7; if necessary try KG(7,3). In either target, any rim coloring
# extends: give vertex 9 the color of 8, then take a closed 7-walk from it.
F = [(0,1,3,2), (0,1,5,4), (1,3,7,5),
     (3,2,6,7), (2,0,4,6), (4,5,7,6)]
E = sorted((u,v) for u in range(8) for v in range(u+1,8)
           if (u^v).bit_count() == 1)
def eid(u,v):
    return E.index(tuple(sorted((u,v))))
FE = [[eid(f[j], f[(j+1)%4]) for j in range(4)] for f in F]
gaps = [g for g in product(range(1,7),repeat=4) if sum(g)==9]
labs = [tuple(min(a,9-a) for a in g) for g in gaps]
lookup, shared, seen = [], [], set()
for es in FE:
    js = [j for j,e in enumerate(es) if e in seen]
    shared.append(js)
    dd = defaultdict(list)
    for l in labs:
        dd[tuple(l[j] for j in js)].append(l)
    lookup.append(dd)
    seen.update(es)

labeled = Counter()
def gen(f, ed):
    if f==6:
        labeled[tuple(ed[i] for i in range(12))] += 1
        return
    es = FE[f]
    for l in lookup[f].get(tuple(ed[es[j]] for j in shared[f]), ()):
        gen(f+1, {**ed, **dict(zip(es,l))})
gen(0,{})
autos = set()
for p in permutations(range(3)):
    for b in range(8):
        def move(v):
            return b ^ sum(((v>>j)&1)<<p[j] for j in range(3))
        autos.add(tuple(eid(move(u),move(v)) for u,v in E))
reps = {}
for d in labeled:
    if d not in reps:
        for a in autos:
            dd = tuple(d[i] for i in a)
            assert dd in labeled
            reps[dd] = d
orbs = Counter()
for d,n in labeled.items():
    orbs[reps[d]] += n

def odd_girth(d):
    # Both parity lengths are realized as rim walks. Replacing an excursion
    # inside a block by the same-parity rim arc never increases its length.
    adj = [[] for _ in range(16)]
    for (u,v),r in zip(E,d):
        for h in (r,9-r):
            for p in (0,1):
                a, b = 2*u+p, 2*v+(p^(h%2))
                adj[a].append((b,h)); adj[b].append((a,h))
    out = 9
    for s in range(0,16,2):
        dist = [99]*16
        dist[s] = 0
        q = [(0,s)]
        while q:
            w,v = heappop(q)
            if w != dist[v]: continue
            if v == s+1:
                out = min(out,w)
                break
            for u,h in adj[v]:
                if w+h < dist[u]:
                    dist[u] = w+h
                    heappush(q, (w+h,u))
    return out

def target(adj):
    n = len(adj)
    walk = [[1<<u for u in range(n)]]
    for h in range(1,9):
        nxt = []
        for u in range(n):
            bits = 0
            for v in adj[u]:
                bits |= walk[-1][v]
            nxt.append(bits)
        walk.append(nxt)
    assert all(walk[7][u] & (1<<u) for u in range(n))
    return {r:[a&b for a,b in zip(walk[r],walk[9-r])] for r in range(1,5)}

c7 = target([[(i-1)%7,(i+1)%7] for i in range(7)])
sets = [sum(1<<j for j in s) for s in combinations(range(7),3)]
kg = target([[j for j,t in enumerate(sets) if not s&t] for s in sets])

def color(d, rel):
    n = len(rel[1])
    adj = [[] for _ in range(8)]
    for (u,v),r in zip(E,d):
        adj[u].append((v,rel[r])); adj[v].append((u,rel[r]))
    def dfs(dom):
        while True:
            change = False
            for u in range(8):
                for v,rows in adj[u]:
                    m = dom[u]; allowed = 0
                    while m:
                        bit = m & -m; m -= bit
                        allowed |= rows[bit.bit_length()-1]
                    keep = dom[v] & allowed
                    if not keep: return None
                    if dom[v] != keep:
                        dom[v] = keep
                        change = True
            if not change: break
        cand = [u for u in range(8) if dom[u].bit_count()>1]
        if not cand:
            return tuple(m.bit_length()-1 for m in dom)
        u = min(cand,key=lambda u:dom[u].bit_count())
        m = dom[u]
        while m:
            bit = m & -m; m -= bit
            child = dom.copy(); child[u] = bit
            ans = dfs(child)
            if ans is not None: return ans
        return None
    # Both targets are vertex-transitive.
    ans = dfs([1] + [(1<<n)-1]*7)
    if ans is not None:
        assert all(rel[r][ans[u]] & (1<<ans[v]) for (u,v),r in zip(E,d))
    return ans

print("edge-compatible: labeled gap tuples, edge vectors, cube orbits:",
      sum(labeled.values()),len(labeled),len(orbs),flush=True)
oc,lc,samples = Counter(),Counter(),{}
for d,n in orbs.items():
    og = odd_girth(d)
    if og < 9:
        key = ("odd girth",og); sol = None
    else:
        sol = color(d,c7)
        if sol is not None:
            key = ("C7",og)
        else:
            sol = color(d,kg)
            key = ("KG only" if sol is not None else "uncolored",og)
    oc[key] += 1; lc[key] += n
    samples.setdefault(key,(d,sol))
print("cube orbits:",dict(oc))
print("labeled gap tuples:",dict(lc))
print("edge order:",E)
print("sample edge vectors, corner color witnesses:",samples)
```
