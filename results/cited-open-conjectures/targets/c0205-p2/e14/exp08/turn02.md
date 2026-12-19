```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, combinations_with_replacement
import networkx as nx

# Strengthen the previous projection: every heavy witness has BOTH sides
# of size >= 4. Here H is the final 9x9 high block, F = H - ab.
#
# For a row-side witness T for xy, |T|=t, the complementary column pool
# M outside its rectangle has size t+2 and contains N(x)-{y}.
# Both sides have size >=2 by endpoint degree 5. Thus a tight witness
# side has size <=13. If it contains r, it must contain every other row
# l with N(l) <= N(r): adding l otherwise contradicts expansion.
#
# t=2: the nonendpoint l has degree 4 and N(l)=M=N(x)-{y}.
# Hence no other F-edge xz can be critical: its tight row side would
# contain l, which also hits z. Thus x is an F-leaf. Even when marked,
# x has at most one high neighbor other than y; l needs at least two
# high neighbors (max low-low degree <=2). Contradiction.
#
# t=3: its opposite side uses 11 of the 12 available zero incidences
# at x. Now every other edge costs >=2 there, so again x is an F-leaf.
# The 5 columns of M include >=3 low columns. If both nonendpoints
# are low, each needs >=2 low-low entries, but only 3 exist altogether.
# If one is high and one low, the high row has neighborhood M and
# dominates the low one. It cannot have an F-edge to ANY high neighbor
# of the low row, by tightness as above. But at most one high neighbor
# of the high row is protected, while the low row has >=2.
# If both are high they have identical neighborhoods M. Neither can
# have an F-edge, so two F-isolates waste 24 > 18*12-15*13=21.
# The column-side argument is identical.
#
# Test joint local packing with this bound. A side profile records
# (number of high nonendpoints, total low vertices, mask of low
# vertices incident with low-low entries). Other low vertices are
# interchangeable AT ONE ENDPOINT. We do not assume interchangeability
# across endpoints in an actual matrix; this is a necessary projection.

shapes = [
    ((0,0),(1,1),(2,2)),
    ((0,0),(1,0),(2,1)),
    ((0,0),(0,1),(1,2)),
    ((0,0),(0,1),(1,0)),
]

def low_profiles(edges):
    active = max(i for i,j in edges)+1
    N = [sum(1 << j for a,j in edges if a == i) for i in range(active)]
    union = [0]*(1 << active)
    for m in range(1,len(union)):
        bit = m & -m
        union[m] = union[m^bit] | N[bit.bit_length()-1]
    result = []
    for m in range(1 << active):
        for off in range(9-active):
            p = m.bit_count()+off
            # Every nonempty subset of these low rows must expand by
            # 3. All its high neighbors lie outside the opposite side.
            need = 0
            sub = m
            while True:
                u = off+sub.bit_count()
                if u:
                    need = max(need,u+3-union[sub].bit_count())
                if not sub:
                    break
                sub = (sub-1)&m
            result.append((p,m,need,union[m]))
    return active,result

@lru_cache(None)
def tables(shape):
    E = shapes[shape]
    ar,R = low_profiles(E)
    ac,C = low_profiles(tuple((j,i) for i,j in E))
    pairs = defaultdict(list)
    for t in range(4,12):
        w = 15-t
        for p,m,kr,nl in R:
            rh = t-p
            if not 1 <= rh <= 9:
                continue
            for q,n,kc,_ in C:
                ch = w-q
                if (1 <= ch <= 9 and not nl & n and
                    kr <= 9-ch and kc <= 9-rh):
                    pairs[t].append(((rh-1,p,m),(ch-1,q,n)))
    return (ar,ac),pairs

def code(adj, colors, v, parent):
    return colors[v],tuple(sorted(code(adj,colors,w,v)
                                  for w in adj[v] if w != parent))

def solve(adj, col, mark, shape):
    n = len(adj)
    if n == 1:
        return True
    active,pairs = tables(shape)
    par = [-1]*n
    order = [0]
    for v in order:
        for w in adj[v]:
            if w != par[v]:
                par[w] = v
                order.append(w)
    dh = [len(adj[v])+(v in mark) for v in range(n)]
    # For the side of a tree edge containing v, with s tree vertices,
    # its same-shore witness size is 1+s+sum(slack) on those vertices.
    # This follows by summing incidence costs over the s-1 internal
    # edges and the single boundary incidence. Every leaf wastes >=2.
    size = [1]*n
    leaves = [int(len(a)==1) for a in adj]
    for v in reversed(order[1:]):
        size[par[v]] += size[v]
        leaves[par[v]] += leaves[v]
    offers = {}
    for v in reversed(order):
        hi_cap = 9-dh[v]
        lo_cap = 3+dh[v]
        off_cap = 8-active[1-col[v]]
        def fits(h,l,m):
            return h<=hi_cap and l<=lo_cap and l-m.bit_count()<=off_cap
        states = {(0,0,0)}
        for w in adj[v]:
            if w == par[v]:
                continue
            nxt = set()
            for a,b,c in states:
                for h,l,m in offers[w]:
                    if not c&m and fits(a+h,b+l,c|m):
                        nxt.add((a+h,b+l,c|m))
            states = nxt
            if not states:
                return False
        if v == 0:
            return bool(states)
        lower = max(4,1+size[v]+2*leaves[v])
        upper = min(11,14-(n-size[v])-2*(leaves[0]-leaves[v]))
        out = set()
        tested = {}
        for own_t in range(lower,upper+1):
            row_t = own_t if col[v]==0 else 15-own_t
            for row,colprof in pairs[row_t]:
                own,opp = (row,colprof) if col[v]==0 else (colprof,row)
                if own in out:
                    continue
                if opp not in tested:
                    h,l,m = opp
                    tested[opp] = any(not c&m and fits(a+h,b+l,c|m)
                                      for a,b,c in states)
                if tested[opp]:
                    out.add(own)
        if not out:
            return False
        offers[v] = out

# Each nontrivial component has at least two leaves, hence order <=9.
# Canonicalize both the shore coloring and the two optional marks,
# retaining the distinction between row and column shores.
groups = defaultdict(list)
component_count = Counter()
for n in range(1,10):
    trees = [nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)
    for G in trees:
        adj = tuple(tuple(G[v]) for v in range(n))
        if max(map(len,adj))>4 or n+2*sum(len(a)==1 for a in adj)>13:
            continue
        centers = nx.center(G)
        c0 = nx.bipartite.color(G)
        seen = set()
        for flip in range(2):
            col = tuple(c0[i]^flip for i in range(n))
            key = min(code(adj,col,v,-1) for v in centers)
            if key in seen:
                continue
            seen.add(key)
            marked_seen = set()
            options = []
            for a,b in product([-1]+[i for i in range(n) if col[i]==0],
                               [-1]+[i for i in range(n) if col[i]==1]):
                if a>=0 and b in adj[a]:
                    continue
                mark = frozenset(i for i in (a,b) if i>=0)
                c = tuple(2*col[i]+int(i in mark) for i in range(n))
                mk = min(code(adj,c,v,-1) for v in centers)
                if mk in marked_seen:
                    continue
                marked_seen.add(mk)
                flag = int(a>=0)+2*int(b>=0)
                mask = sum((1<<sh) for sh in range(4) if solve(adj,col,mark,sh))
                options.append((mk,flag,mask))
            groups[n].append((key,col.count(0),options))
            component_count[n] += 1

before = Counter()
after = Counter()
unmarked_before = unmarked_after = 0
by_parts = Counter()
for ns in combinations_with_replacement(range(1,10),3):
    if sum(ns)!=18:
        continue
    for tup in product(*(groups[n] for n in ns)):
        if sum(z[1] for z in tup)!=9:
            continue
        if any(ns[i]==ns[i+1] and tup[i][0]>tup[i+1][0] for i in range(2)):
            continue
        unmarked_before += 1
        anyhit = False
        for dec in product(*(z[2] for z in tup)):
            if any(tup[i][0]==tup[i+1][0] and dec[i][0]>dec[i+1][0]
                   for i in range(2)):
                continue
            flags = [d[1] for d in dec]
            if sum(bool(f&1) for f in flags)!=1 or sum(bool(f&2) for f in flags)!=1:
                continue
            m = dec[0][2]&dec[1][2]&dec[2][2]
            before[ns] += 1
            if m:
                anyhit = True
                after[m] += 1
                by_parts[ns] += 1
        unmarked_after += anyhit
print("unmarked colored forests: after leaf bound, after local packing:",
      unmarked_before,unmarked_after)
print("inequivalent marked forests before local packing:",sum(before.values()))
print("marked survivors by low-low shape (matching, shared col, shared row, path):",
      [sum(v for m,v in after.items() if m&(1<<i)) for i in range(4)])
print("marked forests surviving any shape:",sum(after.values()))
print("component orders: marked before -> surviving any shape:",
      [(s,before[s],by_parts[s]) for s in sorted(before)])
```
