```python
from collections import Counter
from itertools import combinations
from operator import itemgetter
import networkx as nx

# Enumerate unmarked K up to isomorphism, allowing exchange of the
# bipartition sides (digraph converse). A connected bicyclic graph has
# a theta, figure-eight, or dumbbell 2-core, with rooted trees attached.
# Marks cannot be bridges, so their orbits are computed entirely on the
# core, under the automorphisms preserving its rooted-tree decorations.

def cores():
    for a in range(1, 16):
        for b in range(a, 16):
            for c in range(b, 16):
                if a+b+c-1 > 16 or (a == b == 1) or len({a%2,b%2,c%2}) != 1:
                    continue
                G = nx.Graph()
                z = 2
                for length in (a,b,c):
                    nx.add_path(G, [0,*range(z,z+length-1),1])
                    z += length-1
                yield ("theta",a,b,c), G
    for a in range(4,17,2):
        for b in range(a,17,2):
            for l in range(17):
                if a+b+l-1 > 16:
                    continue
                G = nx.cycle_graph(a)
                z = a
                if l:
                    nx.add_path(G,[0,*range(z,z+l)])
                    anchor = z+l-1
                    z += l
                else:
                    anchor = 0
                nx.add_path(G,[anchor,*range(z,z+b-1),anchor])
                yield ("dumbbell" if l else "figure-eight",a,b,l), G

# AHU codes: two rooted trees have the same ID exactly when their
# sorted child-ID tuples agree. The smallest core has five vertices.
children = [()]
size = [1]
balance = [1]  # root's color class minus opposite class
interior_max = [0]
planted_max = [1]
by_extras = [[0]]
def forests(rem, lo):
    if not rem:
        yield ()
        return
    for v in range(lo,len(size)):
        if size[v] > rem:
            break
        for tail in forests(rem-size[v],v):
            yield (v,)+tail

for s in range(2,13):
    new = list(forests(s-1,0))
    by_extras.append(list(range(len(size),len(size)+len(new))))
    for ch in new:
        children.append(ch)
        size.append(s)
        balance.append(1-sum(balance[t] for t in ch))
        im = max((planted_max[t] for t in ch),default=0)
        interior_max.append(im)
        planted_max.append(max(im,1+len(ch)))
assert list(map(len,by_extras)) == [1,1,2,4,9,20,48,115,286,719,1842,4766]

def census(G):
    m = len(G)
    assert set(G) == set(range(m)) and G.number_of_edges() == m+1
    deg = [G.degree(r) for r in range(m)]
    col = nx.bipartite.color(G)
    sign = [1 if col[r] else -1 for r in range(m)]
    edges = [tuple(sorted(e)) for e in G.edges()]
    marks = []
    for e,f in combinations(edges,2):
        if len(set(e+f)) != 4:
            continue
        H = G.copy()
        H.remove_edges_from((e,f))
        if nx.is_tree(H):
            marks.append((frozenset((e,f)),sum(1<<r for r in e+f)))

    ident = tuple(range(m))
    perms = sorted(tuple(g[r] for r in range(m)) for g in
                   nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    assert perms[0] == ident
    getters = [itemgetter(*p) for p in perms]
    fixed = []
    for p in perms:
        fixed.append([mask for pair,mask in marks if
                      frozenset(tuple(sorted((p[x],p[y]))) for x,y in pair) == pair])
    path_cache = {}
    counts = Counter()
    w = [0]*m

    def record():
        word = tuple(w)
        stab = [0]
        for g in range(1,len(perms)):
            image = getters[g](word)
            if image < word:
                return
            if image == word:
                stab.append(g)
        norb,mod = divmod(sum(len(fixed[g]) for g in stab),len(stab))
        assert not mod
        im = max(interior_max[t] for t in word)
        d = [v+len(children[t]) for v,t in zip(deg,word)]
        delta = max(im,max(d))
        # As a separate census, count mark orbits that leave a path.
        # Removing disjoint marks lowers each touched degree by one.
        path_orb = 0
        if im <= 2 and delta <= 3:
            need = sum(1<<r for r,v in enumerate(d) if v == 3)
            for g in stab:
                key = g,need
                if key not in path_cache:
                    path_cache[key] = sum(mask & need == need for mask in fixed[g])
                path_orb += path_cache[key]
            path_orb,mod = divmod(path_orb,len(stab))
            assert not mod
        counts[delta,"K"] += 1
        counts[delta,"marks"] += norb
        counts[delta,"K-with-path"] += bool(path_orb)
        counts[delta,"path-marks"] += path_orb

    def decorate(start,left,bal):
        if not left:
            if not bal:
                record()
            return
        if abs(bal) > left:
            return  # each additional vertex changes the balance by ±1
        for r in range(start,m):
            sg = sign[r]
            for h in range(1,left+1):
                for t in by_extras[h]:
                    w[r] = t
                    decorate(r+1,left-h,bal+sg*(balance[t]-1))
            w[r] = 0

    decorate(0,16-m,sum(sign))
    return counts

fields = ("K","marks","K-with-path","path-marks")
def totals(C,ds=range(2,9)):
    return tuple(sum(C[d,f] for d in ds) for f in fields)

family = {}
ncore = Counter()
for key,G in cores():
    C = census(G)
    ncore[key[0]] += bool(totals(C)[0])
    family.setdefault(key[0],Counter()).update(C)
    if key == ("theta",3,5,9):
        print("theta(3,5,9)",fields,totals(C),flush=True)

total = Counter()
for typ,C in family.items():
    total.update(C)
    print(typ,"core types admitting balance",ncore[typ],
          "all",totals(C),"Delta(K)<=4",totals(C,range(2,5)),flush=True)
print("all families",fields,totals(total),flush=True)
print("by Delta(K)",{d:totals(total,[d]) for d in range(2,9)},flush=True)

# Independent path census. Every path-yielding marked K is obtained
# by adding two disjoint missing opposite-color edges to this path.
missing = [(x,y) for x in range(16) for y in range(x+3,16,2)]
pm = {(e,f) for e,f in combinations(missing,2) if len(set(e+f)) == 4}
def rev(m):
    return tuple(sorted((15-y,15-x) for x,y in m))
p_orb = {min(m,rev(m)) for m in pm}
print("independent path census: labelled, reversal-fixed, orbits",
      len(pm),sum(m == rev(m) for m in pm),len(p_orb))
assert totals(total)[3] == len(p_orb) == 483
```
