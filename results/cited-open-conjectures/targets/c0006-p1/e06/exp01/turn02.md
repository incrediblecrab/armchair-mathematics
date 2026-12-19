```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

# Start with the cycle in the 21 retained vertices from the research log.
# Replacing anchor i by a higher-degree ordinary vertex of the same type
# preserves the pentagon and strictly decreases its deficit. Such an
# improvement never uses a discarded vertex (the four worst deficits).
# At a local optimum every ordinary type-i vertex has deficit >= h[i],
# the anchor's deficit. Also D + 4*max(h) <= 10.
def skeletons(q):
    sym = [tuple((r + sign*i) % 5 for i in range(5))
           for r in range(5) for sign in (-1, 1)]
    for h in product(range(3), repeat=5):
        D = sum(h)
        if not q <= D <= min(5, 2*q) or D + 4*max(h) > 10:
            continue
        z = D-q  # exceptions with no anchor neighbour
        for attached in combinations_with_replacement(range(5), q-z):
            a = tuple(attached.count(i) for i in range(5))
            if any((tuple(h[i] for i in p), tuple(a[i] for i in p)) < (h,a)
                   for p in sym):
                continue
            s = [h[i]+a[i] for i in range(5)]
            n = tuple(5-q+s[(i-2)%5]+s[(i+2)%5] for i in range(5))
            if min(n) < 1:
                continue
            assert sum(n) == 25-q
            assert all(n[i-1]+n[(i+1)%5]+a[i] == 10-h[i] for i in range(5))
            base_def = sum(x*y for x,y in zip(n,h))
            if base_def <= 10:
                yield h, n, tuple(attached)+(-1,)*z, base_def

def maximum_independent(rows):
    @lru_cache(None)
    def f(mask):
        if not mask:
            return 0
        b = mask & -mask
        i = b.bit_length()-1
        return max(f(mask ^ b), 1+f((mask ^ b) & ~rows[i]))
    return f((1 << len(rows))-1)

def compress(rows):
    groups = {}
    for i,r in enumerate(rows):
        groups.setdefault(r, []).append(i)
    groups = list(groups.values())
    g = nx.Graph()
    for i,C in enumerate(groups):
        g.add_node(i, w=len(C))
        for j,B in enumerate(groups[:i]):
            if rows[C[0]] >> B[0] & 1:
                g.add_edge(i,j)
    return g

def iso(g,k):
    return nx.is_isomorphic(g,k,node_match=lambda a,b:a["w"]==b["w"])

def bits(m):
    return (1 << m)-1

def selects(mask, count):
    # Vertices of this cell are still indistinguishable.
    v = 0
    for _ in range(count):
        b = mask & -mask
        assert b
        v |= b
        mask ^= b
    return v

def partitions(cells, total):
    if not cells:
        if total == 0:
            yield 0
        return
    m, *rest = cells
    lo = max(0,total-sum(b.bit_count() for b in rest))
    for k in range(lo,min(m.bit_count(),total)+1):
        for y in partitions(rest,total-k):
            yield y | selects(m,k)

catalogue = defaultdict(list)
def census(q):
    stats = Counter()
    qgraphs = set()
    for h,n,att,base_def in skeletons(q):
        stats["skeletons"] += 1
        no = sum(n)
        starts = [sum(n[:i]) for i in range(5)]
        anchors = [1 << x for x in starts]
        blocks = [bits(t) << x for t,x in zip(n,starts)]
        ordinary_base = sum(n[i]*n[i-1] for i in range(5))
        pairs = list(combinations(range(q),2))
        for em in range(1 << len(pairs)):
            E = [0]*q
            for j,(u,v) in enumerate(pairs):
                if em >> j & 1:
                    E[u] |= 1 << v
                    E[v] |= 1 << u
            if any(E[e] & E[f] or (att[e] >= 0 and att[e]==att[f])
                   for e,f in pairs if E[e] >> f & 1):
                continue
            maxloss = ordinary_base + 10*q - em.bit_count() - 120
            if maxloss < 0:
                continue
            # Profile = counts of ordinary neighbours at each type.
            pools = []
            for e,p in enumerate(att):
                rng = []
                for i,t in enumerate(n):
                    if p >= 0 and (p-i)%5 in (1,4):
                        rng.append((0,))
                    else:
                        fixed = int(p==i)
                        rng.append(range(fixed, t+fixed))
                pool = []
                for u in product(*rng):
                    degree = sum(u)+E[e].bit_count()
                    if not base_def <= degree <= 10:
                        continue
                    if sum(u[i]*u[i-1] for i in range(5)) > maxloss:
                        continue
                    # Each blue anchor--exception pair needs a common
                    # ordinary neighbour or an attached exceptional neighbour.
                    if any(i != p and not (u[i-1] or u[(i+1)%5])
                           and not any(att[f]==i and E[e] >> f & 1
                                       for f in range(q)) for i in range(5)):
                        continue
                    if any(n[i-1]+n[(i+1)%5]-u[i-1]-u[(i+1)%5]+1 > 10
                           for i in range(5)):
                        continue
                    pool.append((u,10-degree))
                pools.append(pool)
            if not all(pools):
                continue
            stats["skeleton_E_with_profiles"] += 1
            base = [blocks[i-1] | blocks[(i+1)%5]
                    for i,t in enumerate(n) for _ in range(t)]
            init_cells = [[b ^ a] for b,a in zip(blocks,anchors)]

            def visit(e, cells, masks, ordrows, deficit, loss):
                if e == q:
                    rows = ordrows + [m | (E[f] << no) for f,m in enumerate(masks)]
                    for f,m in enumerate(masks):
                        for v in range(no):
                            if m >> v & 1:
                                rows[v] |= 1 << (no+f)
                    deg = [r.bit_count() for r in rows]
                    if max(deg)>10 or sum(deg)<240:
                        return
                    if any(deg[j] > 10-h[i] for i in range(5)
                           for j in range(starts[i],starts[i]+n[i])):
                        return
                    stats["degree_edge_pass"] += 1
                    for i,j in combinations(range(25),2):
                        adjacent = (rows[i] >> j) & 1
                        common = rows[i] & rows[j]
                        if (adjacent and common) or (not adjacent and not common):
                            return
                    if maximum_independent(rows)>10:
                        return
                    stats["accepted_encodings"] += 1
                    g = compress(rows)
                    key = (len(g),g.number_of_edges(),
                           tuple(sorted((v["w"],g.degree(i)) for i,v in g.nodes(data=True))))
                    store = catalogue[key]
                    for index,other in enumerate(store):
                        if iso(g,other):
                            break
                    else:
                        index = len(store)
                        store.append(g)
                        print("NEW weighted quotient:",
                              tuple(v["w"] for _,v in g.nodes(data=True)),
                              tuple(sum(1 << j for j in g.neighbors(i)) for i in g),
                              "red edges",sum(deg)//2,"first q",q,flush=True)
                    qgraphs.add((key,index))
                    return
                p = att[e]
                for u,d in pools[e]:
                    if deficit+d > 10:
                        continue
                    choices = [tuple(partitions(cells[i],u[i]-int(i==p)))
                               for i in range(5)]
                    for parts in product(*choices):
                        m = sum(parts) | (anchors[p] if p>=0 else 0)
                        if any((E[e] >> f & 1) and (m & old)
                               for f,old in enumerate(masks)):
                            continue
                        removed = sum((ordrows[v] & m).bit_count()
                                      for v in range(no) if m >> v & 1)//2
                        if loss+removed > maxloss:
                            continue
                        newrows = [r & ~m if m >> v & 1 else r
                                   for v,r in enumerate(ordrows)]
                        newcells = [[x for b in c for x in (b & m,b & ~m) if x]
                                    for c in cells]
                        visit(e+1,newcells,masks+[m],newrows,deficit+d,loss+removed)
            visit(0,init_cells,[],base,base_def,0)
    print("q",q,"census",dict(stats),"distinct quotients",len(qgraphs),flush=True)

for q in range(1,6):
    print("q",q,"locally optimal skeletons by (D, ordinary deficit lower bound):",
          sorted(Counter((sum(h),d) for h,n,att,d in skeletons(q)).items()),flush=True)
for q in (1,2):
    census(q)
```
