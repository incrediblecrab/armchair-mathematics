```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

# Exact shared-T-order projection for the tight 18-vertex branches at s=26.
# H=T+C+z is one of N_R(0),N_R(2). C is a blue K5, z is blue to
# its marked anchor, and e(T)=37. Every vertex has at most five blue
# neighbours in T (the 13-vertex AP6-free edge cap is 42).
#
# Let Y=N_B(z) intersect T, and let r be the number of red z-C edges.
# r>=1. For each red z-c, T\(Y union N_B(c)) is a blue clique, size <=5,
# since a red pair there would complete a red K4 in H. Thus
# e(H)>=52+|Y|+r*(6-|Y|). Equality at 58 requires r=1, four twins F
# in C blue to z,c and entirely red to T, and a partition T=Y+L+K
# with L=N_B(c) intersect T, |K|=5. zc is red. Both Y,L have size <=5.
# Test *every* order of this skeleton, including nonconsecutive twins.
V = tuple(range(12))
ALL = (1 << 12)-1
g = 0x55295ebbc15c780
B = [0]*12
G = nx.Graph()
G.add_nodes_from(V)
for t,(a,b) in enumerate(combinations(V,2)):
    if not (g >> t) & 1:
        B[a] |= 1 << b
        B[b] |= 1 << a
        G.add_edge(a,b)
assert G.number_of_edges() == 37
aut = [tuple(p[i] for i in V) for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
roots = ((1,5),(1,9),(8,5))
root_orbits = [{(p[i],p[j]) for p in aut} for i,j in roots]

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def step(right, four, blue):
    # blue positions in the prefix adjacent to the appended right endpoint.
    if four & (blue ^ (blue & -blue)):
        return None
    h = right & blue
    return right | blue, four | (blue & ((1 << max(0,h.bit_length()-1))-1))

orders = []
def rec(order, left, stabilizer, right, four):
    if not left:
        orders.append(tuple(order))
        return
    todo = left
    while todo:
        b = todo & -todo
        v = b.bit_length()-1
        orbit = {p[v] for p in stabilizer}
        todo &= ~sum(1 << x for x in orbit)
        blue = sum(((B[v] >> x) & 1) << j for j,x in enumerate(order))
        s = step(right,four,blue)
        if s is not None:
            rec(order+[v], left^b, [p for p in stabilizer if p[v]==v], *s)

rec([], ALL, aut, 0, 0)
assert len(orders)==30
print("T automorphisms, order representatives, distinguished root orbit sizes:",
      len(aut),len(orders),list(map(len,root_orbits)),flush=True)

# For fixed base order of T,z,c on 14 positions, bit t encodes the t-th
# shuffle with four identical F vertices. Build forbidden-shuffle tables
# straight from six-sets and the five required edges, including six-sets
# containing no twin. Nothing restricts an edge not in the path.
base = tuple(range(14))
edge = {ij:1<<t for t,ij in enumerate(combinations(base,2))}
path = ((0,5),(1,5),(1,4),(2,4),(2,3))
shuffles = list(combinations(range(18),4))
FULL = (1<<len(shuffles))-1
# prefix[t][i] counts twins before base position i in shuffle t.
prefs = []
for f in shuffles:
    fs = set(f)
    old = [i for i in range(18) if i not in fs]
    prefs.append((0,)+tuple(x-i for i,x in enumerate(old))+(4,))

@lru_cache(None)
def interval(lo,hi,n):
    # between base positions lo,hi, with -1 and 14 as sentinels
    return sum(1<<t for t,p in enumerate(prefs) if p[hi+1]-p[lo+1]>=n)

tables = {e:defaultdict(int) for e in edge}
for k in range(2,7):
    for oldroles in combinations(range(6),k):
        ranks = {v:i for i,v in enumerate(oldroles)}
        required = [(ranks[a],ranks[b]) for a,b in path if a in ranks and b in ranks]
        contacts = {ranks[a] for a,b in path if a in ranks and b not in ranks}
        contacts |= {ranks[b] for a,b in path if b in ranks and a not in ranks}
        if len(contacts)>2:
            continue
        roles = (-1,)+oldroles+(6,)
        gaps = [(i,roles[i+1]-roles[i]-1) for i in range(k+1) if roles[i+1]>roles[i]+1]
        for old in combinations(base,k):
            needs = sum(edge[old[a],old[b]] for a,b in required)
            ext = (-1,)+old+(14,)
            hit = FULL
            for i,h in gaps:
                hit &= interval(ext[i],ext[i+1],h)
            if not hit:
                continue
            if len(contacts)==2:
                endpoints = [tuple(sorted(old[i] for i in contacts))]
            elif contacts:
                a = old[next(iter(contacts))]
                endpoints = [tuple(sorted((a,b))) for b in base if b!=a]
            else:
                endpoints = tables.keys()
            for e in endpoints:
                if not (needs & edge[e]):  # zc is red
                    tables[e][needs] |= hit
print("built exact tables for",len(tables),"connector placements and",len(shuffles),
      "four-twin shuffles",flush=True)

splits = []
for K in combinations(V,5):
    if not all(B[a] & (1<<b) for a,b in combinations(K,2)):
        continue
    rest = sorted(set(V)-set(K))
    for n in range(2,6):
        for ys in combinations(rest,n):
            Y = sum(1<<i for i in ys)
            L = sum(1<<i for i in rest if not Y & (1<<i))
            admissible = set()
            for h,ro in enumerate(root_orbits):
                for i,j in ro:
                    if not (L & ((1<<i)|(1<<j))):
                        if Y & (1<<i) and not Y & (1<<j):
                            admissible.add((h,i,j,0))
                        if Y & (1<<j) and not Y & (1<<i):
                            admissible.add((h,i,j,1))
            if admissible:
                splits.append((Y,L,admissible))
print("root-compatible labelled tight splits:",len(splits),flush=True)

# Compress tables after the ordered T is pinned. Each requirement is
# now a mask of the 24 possible contacts of z,c with T.
proj = defaultdict(set)
examples = {}
tight = Counter()
for oi,o in enumerate(orders):
    live = [False]*len(splits)
    for (a,b),tbl in tables.items():
        others = [v for v in base if v!=a and v!=b]
        fixed_red = sum(edge[others[i],others[j]] for i,j in combinations(V,2)
                        if not B[o[i]] & (1<<o[j]))
        cross = {}
        for i,v in enumerate(others):
            cross[edge[tuple(sorted((a,v)))]] = 1<<o[i]
            cross[edge[tuple(sorted((b,v)))]] = 1<<(12+o[i])
        crossmask = sum(cross)
        compressed = defaultdict(int)
        for need,bad in tbl.items():
            if need & fixed_red:
                continue
            rem = need & crossmask
            q = 0
            while rem:
                u = rem & -rem
                q |= cross[u]
                rem ^= u
            compressed[q] |= bad
        always = compressed.pop(0,0)
        if always==FULL:
            continue
        items = sorted(compressed.items(),key=lambda x:-x[1].bit_count())
        for si,(Y,L,ad) in enumerate(splits):
            if live[si]:
                continue
            for rev in (0,1):
                m = (L | (Y<<12)) if rev else (Y | (L<<12))
                good = FULL ^ always
                for q,bad in items:
                    if m&q == q:
                        good &= ~bad
                        if not good:
                            break
                if not good:
                    continue
                live[si] = True
                # Independently validate a surviving order by literal six-sets.
                z,c = (b,a) if rev else (a,b)
                core = list(o)
                core.insert(a,13 if rev else 12)
                core.insert(b,12 if rev else 13)
                assert core[z]==12 and core[c]==13
                fpos = shuffles[(good & -good).bit_length()-1]
                it = iter(core)
                seq = tuple(14+fpos.index(j) if j in fpos else next(it) for j in range(18))
                def blue(i,j):
                    u,v = sorted((i,j))
                    if v<12: return bool(B[u] & (1<<v))
                    if u<12: return bool(((Y if v==12 else L if v==13 else 0)>>u)&1)
                    return v>=14
                for key in ad:
                    proj[oi,key].add((Y,L))
                    h = key[0]
                    if (h,key[-1]) not in examples:
                        assert sum(blue(u,v) for u,v in combinations(seq,2))==58
                        assert not any(all(not blue(u,v) for u,v in combinations(t,2))
                                       for t in combinations(seq,4))
                        assert not any(all(blue(t[p],t[q]) for p,q in path)
                                       for t in combinations(seq,6))
                        examples[h,key[-1]] = (key[1:3],hex(Y),hex(L),seq)
                break
    tight[sum(live)] += 1
print("number of feasible tight splits per T-order representative -> frequency:",sorted(tight.items()))
print("example H for each feasible (root type, connector side); 12=z,13=c,14..17=F:",examples)

# Combine the two 58-edge projections using the SAME rooted T order.
# Quotient only by T automorphisms, keeping the root roles distinguished.
# Counts here are necessary projections, not compatible 25-vertex graphs.
for h,ro in enumerate(root_orbits):
    hist = Counter()
    pairs = 0
    feasible = [0,0]
    for oi in range(len(orders)):
        for i,j in ro:
            l,r = (proj.get((oi,(h,i,j,d)),()) for d in (0,1))
            feasible[0] += bool(l)
            feasible[1] += bool(r)
            hist[bool(l),bool(r)] += 1
            pairs += len(l)*len(r)
    print("root",roots[h],"common rooted orders by (left58,right58):",dict(hist),
          "ordered split pairs:",pairs)
```
