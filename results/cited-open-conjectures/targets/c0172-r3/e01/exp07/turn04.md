```python
from itertools import product, permutations, combinations
from functools import reduce
from operator import and_
from collections import Counter

# Test whether the full tower relation has an exact simpler interface
# for gluing: local feasibility implies all three outer corners can
# meet their targets simultaneously, without any exterior help.
C = range(4)
faces = [tuple(j for j in range(3) if j != i) + (3+i,) for i in range(3)]
faces += [tuple(3+j for j in range(3) if j != i) + (i,) for i in range(3)]
inc = [sum(1 << f for f,t in enumerate(faces) if v in t) for v in range(6)]
subsets = [sum(1 << m for m in range(64) if not (m & ~e)) for e in range(64)]
hits = [sum(1 << m for m in range(64) if m & e) for e in range(64)]
local = Counter()
for O in product(C, repeat=3):
    realized = 0
    for I in permutations(C, 3):
        c = O + I
        eligible = sum(1 << f for f,t in enumerate(faces) if len({c[v] for v in t}) == 3)
        seen = [{c[w] for w in range(6) if w % 3 != v % 3} for v in range(6)]
        for g in C:
            masks = subsets[eligible]
            for v,s in enumerate(seen):
                if len(s) < 3:
                    masks &= hits[inc[v]] if len(s | {g}) >= 3 else 0
            realized |= masks
    # Guarding a face with two equally colored outer corners is
    # impossible: its degree-three guard could never see three colors.
    forbidden = sum(1 << f for f,(j,k,_) in enumerate(faces[:3]) if O[j] == O[k])
    necessary = subsets[63 ^ forbidden]
    assert realized == necessary, (O, realized ^ necessary)
    local[len(set(O))] += realized.bit_count()
print("certified (outer coloring, shell mask) pairs by number of outer colors:",
      sorted(local.items()), "out of", 64*64)

# Every witness above has a rainbow inner triangle, so the same test
# applies inductively to arbitrary subsequent masks and either cap.
# A lone terminal guard is signature 7 (give it the fourth color).
# -1 = bare triangle; 0..7 = active, with exactly those outer pair
# inequalities, and all its corners simultaneously satisfied.
F = [(p,i,i+1) for p in (0,1) for i in (2,3,4)]
V = range(6)
adj = [set() for _ in V]
for t in F:
    for u,v in combinations(t,2):
        adj[u].add(v)
        adj[v].add(u)
colors = list(product(C, repeat=6))
ALL = (1 << len(colors)) - 1
def indicator(pred):
    return sum(1 << j for j,c in enumerate(colors) if pred(c))
base_ok = [indicator(lambda c: len({c[w] for w in adj[v]}) >= min(3,len(adj[v])))
           for v in V]
edge_ok = {(u,v): indicator(lambda c: c[u] != c[v]) for u,v in combinations(V,2)}
face_ok = []
for t in F:
    pair_ok = [edge_ok[tuple(sorted(t[j] for j in range(3) if j != i))] for i in range(3)]
    face_ok.append([reduce(and_, (pair_ok[i] for i in range(3) if q >> i & 1), ALL)
                    for q in range(8)])
corners = [sum(1 << v for v in t) for t in F]
uncovered_ok = [reduce(and_, (base_ok[v] for v in V if not (s >> v & 1)), ALL)
                for s in range(64)]

hist = [Counter() for _ in range(7)]
worst = [len(colors)+1, None, None]
def join(i, possible, covered, active, word):
    if i == 6:
        final = possible & uncovered_ok[covered]
        count = final.bit_count()
        hist[active][count] += 1
        if count < worst[0]:
            j = (final & -final).bit_length()-1
            worst[:] = [count, word, colors[j] if count else None]
        return
    join(i+1, possible, covered, active, word+(-1,))
    for q,ok in enumerate(face_ok[i]):
        join(i+1, possible & ok, covered | corners[i], active+1, word+(q,))

join(0, ALL, 0, 0, ())
print("active faces / distinct parameter words / min and max extendible seed assignments")
for k,H in enumerate(hist):
    print(k, sum(H.values()), min(H), max(H))
print("total words:", sum(sum(H.values()) for H in hist),
      "empty joins:", sum(H[0] for H in hist))
print("minimum, an attaining parameter word, a surviving seed coloring:", worst)
```
