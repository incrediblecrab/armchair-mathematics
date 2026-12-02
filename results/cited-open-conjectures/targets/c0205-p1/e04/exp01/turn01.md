```python
from itertools import combinations, permutations, product, chain
from collections import Counter, defaultdict
from functools import lru_cache
import json, tempfile
import numpy as np

V = tuple(range(7))
F = 127
E = list(combinations(V, 2))
pc = int.bit_count

def transpose(g):
    return tuple(sum(1 << i for i in V if g[i] >> j & 1) for j in V)

@lru_cache(None)
def relabel_table(order):
    p = tuple(order.index(i) for i in V)
    t = [0] * 128
    for x in range(1, 128):
        b = x & -x
        t[x] = t[x ^ b] | (1 << p[b.bit_length()-1])
    return tuple(t)

def local_cuts(g):
    # All local partitions (X,Y); the omitted vertices are S.
    # Empty local sides are allowed because the global sides need not be empty.
    un = [0] * 128
    for x in range(1, 128):
        b = x & -x
        un[x] = un[x ^ b] | g[b.bit_length()-1]
    out = [[], [], []]
    for s in range(128):
        if pc(s) > 2:
            continue
        alive = F ^ s
        x = alive
        while True:
            y = alive ^ x
            if not (un[x] & y):
                out[pc(s)].append((x, y))
            if not x:
                break
            x = (x-1) & alive
    return out

@lru_cache(None)
def normalization_orders(colors):
    groups = [tuple(i for i in V if colors[i] == c) for c in sorted(set(colors))]
    return tuple(tuple(chain.from_iterable(o)) for o in product(*(permutations(a) for a in groups)))

def signature(g):
    margin = tuple(4-pc(x) for x in transpose(g))
    colors = tuple((pc(g[i]) == 3, margin[i]) for i in V)
    lc = local_cuts(g)
    cuts = [(x,y) for level in lc for x,y in level if x and y]
    best = None
    for order in normalization_orders(colors):
        t = relabel_table(order)
        key = tuple(sorted((t[x], t[y]) for x,y in cuts))
        if best is None or key < best:
            best, o = key, order
    t = relabel_table(o)
    h = tuple(t[g[i]] for i in o)
    return (tuple(margin[i] for i in o), best), h

shapes = [
    ("3K2", [(0,1),(2,3),(4,5)]),
    ("P3+K2", [(0,1),(1,2),(3,4)]),
    ("P4", [(0,1),(1,2),(2,3)]),
    ("claw", [(0,1),(0,2),(0,3)]),
    ("triangle", [(0,1),(0,2),(1,2)])
]
records = {}
idx = np.arange(1 << 18, dtype=np.uint32)
for name, holes in shapes:
    edges = [e for e in E if e not in holes]
    pos = {e:i for i,e in enumerate(edges)}
    degree = np.array([sum(v in e for e in edges) for v in V], dtype=np.int16)
    out = np.zeros((len(idx),7),dtype=np.int8)
    for k,(i,j) in enumerate(edges):
        reverse = ((idx >> k) & 1).astype(np.int8)
        out[:,i] += 1-reverse
        out[:,j] += reverse
    mar = 4 - degree + out
    valid = np.flatnonzero(((out >= 2) & (out <= 3) & (mar >= 0) & (mar <= 3)).all(axis=1))
    aut = []
    for p in permutations(V):
        if {tuple(sorted((p[i],p[j]))) for i,j in holes} != set(holes):
            continue
        flip = 0
        mapping = []
        for i,j in edges:
            a,b = p[i],p[j]
            bit = 1 << pos[tuple(sorted((a,b)))]
            mapping.append(bit)
            if a>b:
                flip |= bit
        aut.append((flip,mapping))
    seen = set()
    orbits = weak_orbits = 0
    for z in map(int,valid):
        if z in seen:
            continue
        ones = [i for i in range(18) if z>>i & 1]
        for flip,mp in aut:
            seen.add(flip ^ sum(mp[i] for i in ones))
        g = [0]*7
        for k,(i,j) in enumerate(edges):
            if z>>k & 1:
                i,j=j,i
            g[i] |= 1<<j
        key,h = signature(tuple(g))
        if key not in records:
            records[key] = [h,0]
        records[key][1] += 1
        orbits += 1
        weak_orbits += any(pc(F ^ (x|y)) == 1 for x,y in key[1])
    assert len(seen) == len(valid)
    print("shape, labeled(valid), orbits, one-deletion-vulnerable orbits:",
          name, len(valid), orbits, weak_orbits, flush=True)

# For fixed port matching and margins, identical local cut signatures give
# identical connectivity and heavy-witness answers for EVERY completion.
with tempfile.NamedTemporaryFile(mode="w", prefix="oriented14-", suffix=".json", delete=False) as f:
    json.dump(list(records.values()), f)
    print("signature representatives [normalized A outmasks, orbit multiplicity]:", f.name)
print("signatures by (already nonstrong, vulnerable to one deletion):",
      Counter((any(pc(F^(x|y))==0 for x,y in cuts),
               any(pc(F^(x|y))==1 for x,y in cuts)) for margins,cuts in records))
print("one-deletion-vulnerable signatures by normalized margin:",
      Counter(m for m,c in records if any(pc(F^(x|y))==1 for x,y in c)))

def rectangles(a,b,ports,rows,cols):
    # b is given in its actual direction. For a heavy arc to be a sole
    # exit, the fixed graph (including the port matching) has zero exits.
    ans = {}
    ac,bc = local_cuts(a),local_cuts(b)
    rs = [sum(rows[i] for i in V if m>>i&1) for m in range(128)]
    cs = [sum(cols[i] for i in V if m>>i&1) for m in range(128)]
    for k in range(3):
        for xa,ya in ac[k]:
            for xb,yb in bc[2-k]:
                if not (xa|xb) or not (ya|yb):
                    continue
                if any((xa>>i & 1) and (yb>>j & 1) for i,j in ports):
                    continue
                if rs[xb]+cs[ya]-10 > 1:
                    continue
                rect = sum(ya << (7*i) for i in V if xb>>i&1)
                large = min(pc(xa)+pc(xb), pc(ya)+pc(yb)) >= 4
                ans[rect] = ans.get(rect,False) or large
    return tuple(ans.items())

def forests(rows,cols,ports):
    forbidden = {(b,a) for a,b in ports}
    options = [list(combinations([j for j in V if cols[j] and (i,j) not in forbidden],
                                 rows[i])) for i in V]
    rem = list(cols)
    def rec(i,comp,m):
        if i == 7:
            assert not any(rem)
            yield m
            return
        for J in options[i]:
            if any(not rem[j] for j in J):
                continue
            labels = {comp[j] for j in J}
            if len(labels) != len(J):
                continue
            for j in J:
                rem[j] -= 1
            if max(rem) <= 6-i:
                cc = tuple(7+i if x in labels else x for x in comp)
                yield from rec(i+1,cc,m | (sum(1<<j for j in J) << (7*i)))
            for j in J:
                rem[j] += 1
    yield from rec(0,V,0)

def audit(g):
    full = (1<<14)-1
    def reach(u,forbid,edge=None):
        x = front = 1<<u
        while front:
            b = front & -front
            i = b.bit_length()-1
            adj = g[i]
            if edge is not None and edge[0] == i:
                adj &= ~(1<<edge[1])
            new = adj & ~(forbid|x)
            x |= new
            front = (front ^ b) | new
        return x
    ss = [sum(1<<i for i in c) for k in range(3) for c in combinations(range(14),k)]
    checks = []
    for s in ss:
        alive = full^s
        checks.append(all(reach(i,s)==alive for i in range(14) if alive>>i&1))
    witnesses = {}
    for u in range(14):
        for v in range(14):
            if not g[u]>>v&1:
                continue
            for s in ss:
                if s & ((1<<u)|(1<<v)):
                    continue
                x = reach(u,s,(u,v))
                if not x>>v&1:
                    witnesses[u,v] = (s,x)
                    break
    return checks,witnesses

a = tuple(sum(1<<((i+d)%7) for d in (1,2,3) if (i,(i+d)%7) not in
              {(4,0),(5,0),(6,1)}) for i in V)
b = transpose(a)
marg = tuple(4-pc(x) for x in b)
P = [i for i in V if pc(a[i])==2]
best = -1
for perm in permutations(P):
    ports = tuple(zip(P,perm))
    cuts = rectangles(a,b,ports,marg,marg)
    hist = Counter()
    nf = 0
    for m in forests(marg,marg,ports):
        nf += 1
        covered = 0
        for rect,large in cuts:
            z = m & rect
            if not z:
                break
            if large and not (z & (z-1)):
                covered |= z
        else:
            score = pc(covered)
            hist[score] += 1
            if score > best:
                best = score
                g = list(a) + [(b[i]<<7) | ((m>>(7*i))&127) for i in V]
                for i,j in ports:
                    g[i] |= 1<<(7+j)
                checks,w = audit(g)
                assert all(checks) and len(checks)==106
                print("seed record: masks, deletion passes, heavy witnesses (unrestricted):",
                      g, sum(checks), {e:sx for e,sx in w.items() if e[0]>=7>e[1]})
                if score == 10:
                    assert len(w)==49
                    print("HIT degree pairs:", [(pc(g[i]),sum(r>>i&1 for r in g)) for i in range(14)])
                    print("deletions in size/lex order:", checks, "all (S,X) masks:", w)
    print("seed matching, forests, strong histogram by large-witness count:",
          ports, nf, dict(sorted(hist.items())), flush=True)
```
