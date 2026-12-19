```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Exact ordered red-pair extensions of the unique 12-set T inside A.
# Keep both insertion gaps, both blue neighbourhoods in T, and the order
# of the two new vertices even when they occupy the same gap.
start = monotonic()
V = tuple(range(12))
P = tuple(combinations(V, 2))
idx = {p:i for i,p in enumerate(P)}
cs = [[1+idx[p] for p in combinations(S,2)] for S in combinations(V,3)]
def path(S):
    a,b,c,d,e,f = S
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
for S in combinations(V,6):
    cs.append([-1-idx[p] for p in path(S)])
cat = []
with Solver(name="g4", bootstrap_with=cs) as sol:
    while sol.solve():
        model = set(sol.get_model())
        T = sum(1<<i for i in range(66) if i+1 in model)
        cat.append(T)
        sol.add_clause([-(i+1) if T>>i&1 else i+1 for i in range(66)])
assert Counter(t.bit_count() for t in cat) == {37:30,38:271}

# Two distinct T's in A must overlap in 11 by turn 6. But the new vertex
# has >=6 blue edges into those 11, giving >=43 on 13 vertices (cap 42).
md = min(sum((T>>i)&1 for i,p in enumerate(P) if v in p) for T in cat for v in V)
print("minimum internal blue degree in catalogue:", md,
      "lower bound on 13-vertex union:", min(map(int.bit_count,cat))+md,
      "cap:", 4*13-10, flush=True)
assert md >= 6
# Consequently a blue-degree-five vertex of A has red neighbourhood T.
# If r_i is its red degree within C=A\T, and h_i its blue degree to T,
# then h_i=0=r_i or h_i>=r_i+1.

full = (1<<12)-1
all_masks = (1<<4096)-1
# sup[m] indexes all 12-bit supersets of m by their integer values.
sup = [all_masks]*4096
for j in V:
    bit = 1<<j
    sup[bit] = sum(1<<x for x in range(4096) if x & bit)
for m in range(1,4096):
    b = m & -m
    if m != b:
        sup[m] = sup[b] & sup[m^b]
weight = [sum(1<<m for m in range(4096) if m.bit_count()==k) for k in range(13)]

@lru_cache(None)
def patterns(g,h=None):
    order = list(V)
    order.insert(g,12)
    if h is not None:
        order.insert(h+1,13)
    out = set()
    for rest in combinations(V,5 if h is None else 4):
        used = set(rest) | ({12} if h is None else {12,13})
        Tbits = m = n = 0
        for a,b in path(tuple(i for i in order if i in used)):
            i,j = sorted((a,b))
            if i==12:  # Requires the red edge between the inserted vertices.
                break
            if j==13: n |= 1<<i
            elif j==12: m |= 1<<i
            else: Tbits |= 1<<idx[i,j]
        else:
            out.add((Tbits,m,n))
    return sorted(out)

def members(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits ^= b

def pair_spectrum(T):
    z = T.bit_count()
    maxh = 42-z
    G = nx.Graph()
    G.add_nodes_from(V)
    G.add_edges_from(p for i,p in enumerate(P) if T>>i&1)
    covers = [full ^ sum(1<<i for i in K) for K in nx.find_cliques(G)]
    legal = []
    left = []
    covers_cache = {}
    for g in range(13):
        good = sum(weight[2:maxh+1])
        for fixed,m,_ in patterns(g):
            if T & fixed == fixed: good &= ~sup[m]
        legal.append(good)
        opts = []
        for m in members(good):
            if m not in covers_cache:
                w = 0
                for c in covers:
                    missing = c & ~m
                    if missing.bit_count()<=maxh:
                        w |= sup[missing]
                covers_cache[m] = w
            if covers_cache[m]:
                opts.append((m,covers_cache[m]))
        left.append(opts)
    hist = Counter()
    for g in range(13):
        for h in range(g,13):
            eligible = [(m,w & legal[h]) for m,w in left[g] if w & legal[h]]
            if not eligible: continue
            forb = defaultdict(int)
            for fixed,m,n in patterns(g,h):
                if T & fixed == fixed: forb[m] |= sup[n]
            for m,possible in eligible:
                # A path using both inserted vertices uses at most two
                # incident T-edges at either vertex.
                for v in members(m):
                    possible &= ~forb.get(1<<v,0)
                for i,j in combinations(members(m),2):
                    possible &= ~forb.get((1<<i)|(1<<j),0)
                if possible:
                    k = m.bit_count()
                    for l in range(2,maxh+1):
                        count = (possible & weight[l]).bit_count()
                        if count:
                            assert z+k+l <= 46
                            hist[tuple(sorted((k,l)))] += count
    return hist

# Unordered C profile lower bound subject to ALL red-edge size conditions
# from the same ordered T. No SAT result for this projection certifies an avoider.
atlas = [G for G in nx.graph_atlas_g() if len(G)==6 and 1<=G.number_of_edges()<=9]
@lru_cache(None)
def splits(n,total):
    if n==0: return ((),) if total==0 else ()
    return tuple((i,)+u for i in range(total+1) for u in splits(n-1,total-i))

@lru_cache(None)
def profile_min(z, signature):
    allowed = set(signature)
    best = 62
    for G in atlas:
        r = G.number_of_edges()
        if any(len(K)>=4 for K in nx.find_cliques(G)): continue
        deg = [G.degree(i) for i in range(6)]
        base = [d+1 if d else 0 for d in deg]
        triangles = [K for K in combinations(range(6),3) if all(G.has_edge(i,j) for i,j in combinations(K,2))]
        for extra in range(max(0,best-z-15+r-sum(base))):
            a = z+15-r+sum(base)+extra
            for u in splits(6,extra):
                hh = [d+x for d,x in zip(base,u)]
                if max(hh)>42-z: continue
                if any(tuple(sorted((hh[i],hh[j]))) not in allowed for i,j in G.edges()): continue
                if any(sum(hh[i] for i in K)<12 for K in triangles): continue
                if any(z+sum(hh[i] for i in S)+sum(not G.has_edge(i,j) for i,j in combinations(S,2))
                       > 38+4*len(S) for k in (2,3,4,5,6) for S in combinations(range(6),k)):
                    continue
                best = min(best,a)
                break
            if best==a: break
    return best

totals = Counter()
signatures = Counter()
mins = Counter()
for T in sorted(cat):
    z = T.bit_count()
    h = pair_spectrum(T)
    totals.update({(z,k):v for k,v in h.items()})
    sig = tuple(sorted(h))
    signatures[z,sig] += 1
    mins[z,profile_min(z,sig)] += 1
print("exact ordered T + red pair counts by (e(T), sorted cross degrees):",
      sorted(totals.items()),flush=True)
print("per-T feasible pair-size signatures, with multiplicities:",sorted(signatures.items()),flush=True)
print("minimum e(A) in size-profile relaxation (62 means none <=61):",sorted(mins.items()),flush=True)
for a in (58,59,60,61):
    print("e(A) =",a,"surviving ordered T counts by e(T):",
          {z:sum(c for (w,k),c in mins.items() if w==z and k<=a) for z in (37,38)},flush=True)
print("elapsed",round(monotonic()-start,1),flush=True)
```
