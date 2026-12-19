```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from random import Random

def edge(u, v):
    return min(u, v), max(u, v)

ports = (1, 2, 3, 9, 10, 11)
internal = set()
for i in range(5):
    j = (i + 1) % 5
    for a, b in ((1, 1), (2, 3), (3, 2)):
        internal.add(edge(4*i+a, 4*j+b))
    if i not in (0, 2):
        internal.update((4*i, 4*i+a) for a in (1, 2, 3))
internal = sorted(internal)
assert len(internal) == 24 and not any(u in ports and v in ports for u,v in internal)
local = internal + [(p, 20+i) for i,p in enumerate(ports)]

def verify(edges, colors):
    graph = set(map(lambda e: edge(*e), edges))
    assert len(graph) == len(edges) == len(colors)
    sizes = []
    for c in range(6):
        F = {edge(*e) for e,k in zip(edges, colors) if k == c}
        U = {v for e in F for v in e}
        assert len(U) == 2*len(F)
        if c >= 2:
            assert {e for e in graph if e[0] in U and e[1] in U} == F
        sizes.append(len(F))
    assert sum(sizes) == len(graph)
    return sizes

def compatible(triple):
    if len({c for c,m in triple}) != 3:
        return False
    return all(not (m >> d & 1) for i,(c,m) in enumerate(triple)
               for j,(d,n) in enumerate(triple) if i != j and d >= 2)

# Turn 1 found the full Cartesian cube of these states in every lobe table.
states = [(c,sum(1<<d for d in ss)) for c in range(6)
          for n in range(int(c < 2), 3)
          for ss in combinations([d for d in range(2,6) if d != c], n)]
good = Counter(sum(c >= 2 for c,m in t) for t in product(states, repeat=3) if compatible(t))
print("one hub copy: compatible ordered triples by number of strong joins", sorted(good.items()))
print("three copies: compatible ordered triples of full lobe records",
      sum(good.values())**3, "out of", len(states)**9)

words = {
    "C": "515313321000444301010210000111",
    "S": "515415341000133401010310222222",
}
perms = list(permutations(range(3)))
specs, star = [], defaultdict(list)
for l in range(3):
    pi = (0, 1, 2+l, 5, 2+(l+1)%3, 2+(l+2)%3)
    v = lambda i: 1+5*l+i
    cycle = [v(i) for i in (0,4,1,2,3)]
    pieces = [(cycle[i],cycle[(i+1)%5],"C") for i in range(5)]
    pieces += [(v(0),v(2),"S"), (v(1),v(3),"S"), (v(4),0,"S")]
    for tail,head,kind in pieces:
        w = [pi[int(c)] for c in words[kind]]
        verify(local, w)
        specs.append((tail,head,w))
        for h, off in ((tail,0),(head,3)):
            rec = []
            for j in range(off, off+3):
                mask = sum(1<<c for c in {w[i] for i,e in enumerate(internal)
                                          if ports[j] in e and w[i] >= 2})
                rec.append((w[24+j],mask))
            star[h].append(rec)

# Exhaust all twist choices affecting each host star. Once the individual
# fragments are valid, these are all possible new distance-one/two conflicts.
assert len(star) == 16 and all(len(arms) == 3 for arms in star.values())
checks = 0
for h,arms in sorted(star.items()):
    for pp in product(perms, repeat=3):
        for k in range(3):
            assert compatible([arm[p[k]] for arm,p in zip(arms,pp)])
        checks += 1
print("universal word: host stars checked", checks, "out of", 16*6**3)
print("hub arms (join color, terminal strong colors):",
      [[(c,tuple(d for d in range(2,6) if m>>d&1)) for c,m in arm] for arm in star[0]])

# Independently check induced endpoints on complete graphs, not just split pieces.
vertices = sorted({v for e in internal for v in e})
def full(layout):
    edges, colors = [], []
    for i,(tail,head,w) in enumerate(specs):
        label = {v:48+18*i+j for j,v in enumerate(vertices)}
        edges.extend((label[u],label[v]) for u,v in internal)
        for side,h in enumerate((tail,head)):
            p = perms[layout[2*i+side]]
            edges.extend((label[ports[3*side+j]],3*h+p[j]) for j in range(3))
        colors.extend(w)
    deg = Counter(v for e in edges for v in e)
    assert len(deg) == 480 and set(deg.values()) == {3}
    return verify(edges, colors)

rng = Random(5383)
for name, layout in (("identity",[0]*48), ("mixed",[rng.randrange(6) for _ in range(48)])):
    print(name, "class sizes", full(layout))
print("labeled choices of endpoint bijections certified by the star checks:", 6**48)
```
