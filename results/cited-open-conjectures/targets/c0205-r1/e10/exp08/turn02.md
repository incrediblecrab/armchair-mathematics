```python
from itertools import combinations
from collections import Counter, deque
from time import monotonic

start = monotonic()
rows = [74,137,266,37,42,14,3600,12545,13316,2136,2640,9376,549,4496]
E = [(u,v) for u,r in enumerate(rows) for v in range(14) if r >> v & 1]
m = len(E)
heavy = [i for i,(u,v) in enumerate(E)
         if rows[u].bit_count()>3 and sum(r>>v & 1 for r in rows)>3]
assert (m,len(heavy)) == (50,11)

def graph(n, edges):
    g = [[] for _ in range(n)]
    for u,v in edges:
        g[u].append(v)
    return g

def board(n):
    sets = [()] + [(u,) for u in range(n)] + list(combinations(range(n),2))
    full = (1<<len(sets))-1
    alive = [full]*n
    for i,s in enumerate(sets):
        for v in s:
            alive[v] ^= 1<<i
    return sets,alive

def flood(g, seeds, alive, omit=None):
    seen = seeds[:]
    q = deque(i for i,s in enumerate(seeds) if s)
    pending = set(q)
    while q:
        u = q.popleft()
        pending.remove(u)
        for v in g[u]:
            if (u,v) == omit:
                continue
            add = seen[u] & alive[v] & ~seen[v]
            if add:
                seen[v] |= add
                if v not in pending:
                    q.append(v)
                    pending.add(v)
    return seen

def strong(g, B):
    sets,alive = B
    left = (1<<len(sets))-1
    seeds = []
    for a in alive:
        seeds.append(a & left)
        left &= ~a
    rev = graph(len(g), ((v,u) for u,r in enumerate(g) for v in r))
    return all(flood(a,seeds,alive)==alive for a in (g,rev))

def witness(g,B,u,v):
    sets,alive = B
    seeds = [0]*len(g)
    seeds[u] = alive[u]
    reachable = flood(g,seeds,alive,(u,v))[v]
    bad = alive[u] & alive[v] & ~reachable
    return sets[(bad&-bad).bit_length()-1] if bad else None

g = graph(14,E)
B14,B28 = board(14),board(28)
assert strong(g,B14) and len(B28[0])==407
rem = [i for i in heavy if witness(g,B14,*E[i]) is None]
bc = [i for i in heavy if i not in rem]
print("base removable and critical heavy arcs:",[E[i] for i in rem],[E[i] for i in bc])

# Normalize on the lexicographically greedy undirected spanning tree.
parent = list(range(14))
def root(x):
    while x != parent[x]:
        x = parent[x]
    return x
tree,chords = [],[]
for i,(u,v) in enumerate(E):
    a,b = root(u),root(v)
    if a==b:
        chords.append(i)
    else:
        tree.append(i)
        parent[a] = b
assert len(chords)==37
tg = [[] for _ in range(14)]
for i in tree:
    u,v = E[i]
    tg[u].append((v,i))
    tg[v].append((u,i))
path = {0:0}
q = [0]
for u in q:
    for v,i in tg[u]:
        if v not in path:
            path[v] = path[u] ^ (1<<i)
            q.append(v)
projection = [0]*m
for j,i in enumerate(chords):
    u,v = E[i]
    cycle = (1<<i)^path[u]^path[v]
    for b in range(m):
        if cycle>>b & 1:
            projection[b] |= 1<<j
print("tree arcs:",[E[i] for i in tree])

# In a gauge, label one copy of each vertex L and the other R.
# An odd arc contributes one L->R crossing. Deleting its L-tail
# covers its out-star; deleting its R-head covers its in-star.
stars = [{i for i,(a,b) in enumerate(E) if a==u} for u in range(14)]
stars += [{i for i,(a,b) in enumerate(E) if b==v} for v in range(14)]
pairs = [sorted(a|b) for a,b in combinations(stars,2)]
def sums(arcs):
    xs = [0]
    for i in arcs:
        p = projection[i]
        xs += [x^p for x in xs]
    return xs

# Complete disconnection test: off the projections of the two deleted
# vertices, the base is strong. Its double cover is strong or splits
# into two strong sheets. In the first case every surviving singleton
# attaches both ways by minimum degree. In the second, any failed cut
# separates the two sheets and hence extends to the L/R gauge above.
# For a base-removable e the same reasoning applies to D-e. Exactly
# one crossing must then escape the two stars: the tested copy of e.
bad = set()
for p in pairs:
    bad.update(sums(p))
print("non-strong / strong normalized signings:",len(bad),(1<<37)-len(bad))
counts = Counter()
for i in rem:
    same = set()
    for p in pairs:
        if i not in p:
            same.update(x ^ projection[i] for x in sums(p))
    same.difference_update(bad)
    counts.update(same)
    print("strong signings with a separator for",E[i],":",len(same))
hist = Counter(counts.values())
hist[0] = (1<<37)-len(bad)-len(counts)
print("exact distribution: number of critical base-removable heavy orbits, strong signings:",sorted(hist.items()))
print("all eleven still possible after exact separator sieve:",hist[len(rem)])

def lifted(s):
    crossed = {E[i] for j,i in enumerate(chords) if s>>j & 1}
    edges = [(u+14*a,v+14*(a^((u,v) in crossed))) for a in (0,1) for u,v in E]
    return graph(28,edges),crossed
def lifted_witness(G,crossed,i):
    u,v = E[i]
    return witness(G,B28,u,v+14*((u,v) in crossed))

# Look for a lift attaining the proven upper bound, checking all 407
# deletions directly and omitting only the representative arc.
rmax = max(counts.values(),default=0)
limit = rmax+len(bc)
best, rec, checked = -1,None,0
for s,num in counts.items():
    if num != rmax:
        continue
    G,crossed = lifted(s)
    assert strong(G,B28)
    w = {i:lifted_witness(G,crossed,i) for i in heavy}
    assert sum(w[i] is not None for i in rem)==num
    critical = [(E[i],w[i]) for i in heavy if w[i] is not None]
    checked += 1
    if len(critical)>best:
        best=len(critical)
        rec=(s,sorted(crossed),critical)
    if best==limit or checked==1500:
        break
print("global upper bound, attained, directly checked top-class signings:",limit,best,checked)
print("attainer (normalized chord mask, crossed arcs, base arcs with upstairs separator):",rec)
print("elapsed:",round(monotonic()-start,2))
```
