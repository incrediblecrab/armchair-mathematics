```python
from collections import Counter
from itertools import combinations, permutations
import networkx as nx

# Extend the same cut test to all marked patches: an (8:3)-coloring gives
# an exact local law by sampling one of eight independent color classes.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def canon(a):
    def visit(cells):
        while True:
            new = []
            for c in cells:
                if c.bit_count() == 1:
                    new.append(c)
                    continue
                groups = {}
                for v in bits(c):
                    key = tuple((a[v] & d).bit_count() for d in cells)
                    groups[key] = groups.get(key, 0) | (1 << v)
                new.extend(groups[k] for k in sorted(groups))
            if len(new) == len(cells):
                break
            cells = new
        if len(cells) == len(a):
            p = [c.bit_length()-1 for c in cells]
            return tuple(sum(1 << j for j,v in enumerate(p) if a[u] >> v & 1) for u in p)
        _,i = min((c.bit_count(),i) for i,c in enumerate(cells) if c.bit_count() > 1)
        c = cells[i]
        return min(visit(cells[:i]+[1 << v,c ^ (1 << v)]+cells[i+1:]) for v in bits(c))
    return visit([(1 << len(a))-1])

def graphs(n):
    layer = set()
    for g in nx.nonisomorphic_trees(n):
        if max(dict(g.degree()).values()) <= 3:
            layer.add(canon(tuple(sum(1 << w for w in g[v]) for v in range(n))))
    while layer:
        yield from sorted(layer)
        nxt = set()
        for a in layer:
            for i,j in combinations([v for v in range(n) if a[v].bit_count() < 3],2):
                if a[i] >> j & 1 or a[i] & a[j]:
                    continue
                b = list(a)
                b[i] |= 1 << j
                b[j] |= 1 << i
                nxt.add(canon(tuple(b)))
        layer = nxt

def marked(a):
    n = len(a)
    T = [v for v in range(n) if a[v].bit_count() == 2]
    if len(T) < 3:
        return
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from((i,j) for i in range(n) for j in bits(a[i]) if i < j)
    if not nx.check_planarity(g)[0]:
        return
    autos = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    unseen = set(combinations(T,3))
    while unseen:
        t = min(unseen)
        unseen.difference_update(tuple(sorted(f[v] for v in t)) for f in autos)
        h = g.copy()
        h.add_edges_from((n,v) for v in t)
        if nx.check_planarity(h)[0]:
            yield t

colors = [c for c in range(256) if c.bit_count() == 3]
allowed = [sum(1 << j for j,y in enumerate(colors) if not x & y) for x in colors]
def signature(cs):
    counts = [0]*8
    for k in range(8):
        counts[sum(((c >> k) & 1) << j for j,c in enumerate(cs))] += 1
    return tuple(counts)

rep = {}
for b in colors:
    for c in colors:
        triple = (7,b,c)
        rep.setdefault(signature(triple), tuple(colors.index(x) for x in triple))
states = sorted(rep)
idx = {s:i for i,s in enumerate(states)}
triples = [rep[s] for s in states]
perms = list(permutations(range(3)))
trans = [[idx[signature(tuple(colors[t[k]] for k in p))] for t in triples] for p in perms]

# Hall inequalities on the Boolean lattice. With integer counts this
# certifies a perfect matching of the individual colors, not just a flow.
ups = [[m for m in range(8) if u >> m & 1] for u in range(1,255)
       if all(not (u >> a & 1) or (u >> b & 1)
              for a in range(8) for b in range(8) if (a & b) == a)]
assert len(ups) == 18
def compatible(x,y):
    return all(sum(x[a] for a in U) <= sum(y[7^a] for a in U) for U in ups)
ok = [sum(1 << j for j,y in enumerate(states) if compatible(x,y)) for x in states]

def profile(a,t):
    n = len(a)
    full = (1 << len(colors))-1
    free = ((1 << n)-1) ^ sum(1 << v for v in t)
    def extend(f,D):
        if not f:
            return True
        v = min(bits(f),key=lambda j:D[j].bit_count())
        f ^= 1 << v
        neighbors = tuple(bits(a[v] & f))
        for col in bits(D[v]):
            E = D.copy()
            for w in neighbors:
                E[w] &= allowed[col]
                if not E[w]:
                    break
            else:
                if extend(f,E):
                    return True
        return False

    sig = 0
    for z,cs in enumerate(triples):
        if any((a[t[i]] >> t[j]) & 1 and colors[cs[i]] & colors[cs[j]]
               for i,j in ((0,1),(0,2),(1,2))):
            continue
        D = [full]*n
        for v,c in zip(t,cs):
            for w in bits(a[v] & free):
                D[w] &= allowed[c]
        if all(D[v] for v in bits(free)) and extend(free,D):
            sig |= 1 << z
    return sig

freq = Counter()
first = {}
for n in range(4,11):
    count = 0
    for a in graphs(n):
        for t in marked(a):
            S = profile(a,t)
            freq[S] += 1
            first.setdefault(S,(a,t))
            count += 1
    print("order, markings, cumulative distinct ordered profiles:",n,count,len(freq),flush=True)
N = sum(freq.values())
assert N == 3782
def transformed(S,P):
    return sum(1 << P[i] for i in bits(S))
def partners(S):
    out = 0
    for i in bits(S):
        out |= ok[i]
    return out
profiles = sorted(freq)
transformed_profiles = {T:[transformed(T,P) for P in trans] for T in profiles}
unresolved = 0
fail = []
for k,S in enumerate(profiles):
    good = partners(S)
    for T in profiles[k:]:
        mult = freq[S]*freq[T] if S != T else freq[S]*(freq[S]+1)//2
        for h,U in enumerate(transformed_profiles[T]):
            if not (good & U):
                unresolved += mult
                if len(fail) < 4:
                    fail.append((first[S],first[T],perms[h]))
print("palette states:",len(states),"number of patch profiles:",len(profiles),
      "min/max states per patch:",min(S.bit_count() for S in profiles),max(S.bit_count() for S in profiles))
print("all unordered pair/matching instances:",3*N*(N+1),
      "without an (8:3) certificate:",unresolved,"first unresolved:",fail)

# Look for a small, permutation-invariant set of mutually compatible
# terminal states that intersects every patch profile.
orbits = sorted({tuple(sorted({P[i] for P in trans})) for i in range(len(states))})
masks = [sum(1 << i for i in orb) for orb in orbits]
graph = nx.Graph()
for h,orb in enumerate(orbits):
    if all((ok[i] & masks[h]) == masks[h] for i in orb):
        graph.add_node(h)
for h,k in combinations(list(graph),2):
    if all((ok[i] & masks[k]) == masks[k] for i in orbits[h]):
        graph.add_edge(h,k)
best = None
for clique in nx.find_cliques(graph):
    if not all(S & sum(masks[h] for h in clique) for S in profiles):
        continue
    for nshape in range(1,len(clique)+1):
        if best and nshape > len(best):
            break
        found = False
        for sub in combinations(sorted(clique),nshape):
            if all(S & sum(masks[h] for h in sub) for S in profiles):
                if best is None or (len(sub),sub) < (len(best),best):
                    best = sub
                found = True
        if found:
            break
print("universal mutually compatible palette shapes (counts for masks 0..7, up to S3):",
      None if best is None else [states[orbits[h][0]] for h in best])
```
