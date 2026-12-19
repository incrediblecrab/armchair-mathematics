```python
from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import or_
import networkx as nx
from sympy import primerange

def mask(xs):
    return sum(1 << x for x in xs)

def submasks(m):
    u = m
    while True:
        yield u
        if not u:
            break
        u = (u - 1) & m

assert set(submasks(0b1011)) == {0, 1, 2, 3, 8, 9, 10, 11}

def rows(m):
    return tuple(i for i in range(m.bit_length()) if m >> i & 1)

def nonlocal_cliques(q, base):
    blocks = [mask((i+a) % q for a in base) for i in range(q)]
    allowed = {u for w in blocks for u in submasks(w)}
    for s in range(1, len(base)+1):
        anchors = {mask((x-t[0]) % q for x in t)
                   for t in combinations(base, s)}
        for anchor in sorted(anchors):
            containing = [w for w in blocks if not anchor & ~w]
            if reduce(or_, containing).bit_count() <= 4:
                continue
            vertices = sorted({u for w in containing for u in submasks(w)
                               if 1 <= u.bit_count() <= s})
            assert anchor in vertices and all((anchor | u) in allowed for u in vertices)
            g = nx.Graph()
            g.add_nodes_from(vertices)
            g.add_edges_from((u,v) for u,v in combinations(vertices, 2)
                             if (u | v) in allowed)
            for clique in nx.find_cliques(g):
                assert anchor in clique
                if reduce(or_, clique).bit_count() > 4:
                    yield s, sorted(clique)

def weight(clique, h):
    return 1 + sum(((1 << h)-1)**u.bit_count() for u in clique)

def point_test(q, b, h, clique=None):
    n = q*h
    full = (1 << n)-1
    D = mask(x for x in range(n) if x % q in (0,1,2,b) and x != 0)
    B = full ^ D
    shifts = [((B << t) | (B >> (n-t))) & full for t in range(n)]
    witness = {}
    for t, Bt in enumerate(shifts):
        for u in submasks(full ^ Bt):
            witness.setdefault(u, t)
    if clique is None:
        holes = list(submasks(D))
    else:
        holes = [0]
        for u in clique:
            fibres = [mask(r+k*q for k in range(h)) for r in rows(u)]
            holes.extend(map(sum, product(*(tuple(submasks(f))[:-1] for f in fibres))))
        assert len(holes) == weight(clique,h)
    assert len(holes) == len(set(holes))
    missing = 255
    assert n < missing
    record = bytearray()
    for j,x in enumerate(holes):
        for k in range(j+1):
            u = x | holes[k]
            t = witness.get(u, missing)
            if t != missing:
                assert not (u & shifts[t]) and not (u >> t & 1)
            record.append(t)
    hist = Counter(record)
    failures = hist.pop(missing,0)
    return len(holes), len(record), failures, dict(sorted(hist.items()))

best = {}
ap_bounds = {}
tested = 0
for q in map(int, primerange(7,44)):
    for b in range(3,q):
        tested += 1
        for base, hs in [((1,2,b),(1,)), ((0,1,2,b),(2,3))]:
            for s,clique in nonlocal_cliques(q,base):
                for h in hs:
                    val = weight(clique,h)
                    if h not in best or val > best[h][0]:
                        best[h] = (val,q,b,s,clique)
                    if b == 3 and q in (7,11) and h > 1:
                        key = (q,h,s)
                        ap_bounds[key] = max(val,ap_bounds.get(key,0))

print("parameter pairs per h:", tested)
for h in (1,2,3):
    val,q,b,s,clique = best[h]
    target = 1 << (4*h-1)
    print("h, target, largest nonlocal upper bound, q, b, anchor size:",
          h,target,val,q,b,s)
    print("supports:", list(map(rows,clique)))
    print("point test (size, pairs incl self, failures, shift histogram):",
          point_test(q,b,h,clique))
    canonical = point_test(7,4,h)
    assert canonical[:3] == (target,target*(target+1)//2,0)
    print("canonical (q=7,b=4):",canonical)

print("AP row bounds (0 = no nonlocal clique); columns s=1,2,3,4")
for q in (7,11):
    for h in (2,3):
        print(q,h,[ap_bounds.get((q,h,s),0) for s in (1,2,3,4)])
```
