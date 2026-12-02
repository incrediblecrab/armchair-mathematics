```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from time import monotonic
import networkx as nx

# Capacity tables: entry (l,r,i,j) contains the attainable half-imbalances
# of the internal sites and their children, using at most i,j monochromatic
# incidences at the two junctions. Smaller incidence usage is always better.
@lru_cache(None)
def path_options(w, l, r):
    ans = set()
    for inside in product((0, 1), repeat=len(w)):
        x = (l,) + inside + (r,)
        score = {0}
        for k, letter in enumerate(w, 1):
            same = int(x[k-1] == x[k]) + int(x[k+1] == x[k])
            if same == 2:
                break
            if letter == "B":
                shifted = {z + 2*x[k]-1 for z in score}
                score = shifted if same else shifted | score
        else:
            ans.update((int(l == x[1]), int(r == x[-2]), z) for z in score)
    return tuple(sorted(ans))

def dominates(easier, harder):
    return all(any(a <= i and b <= j and v == z
                   for a, b, v in path_options(easier, l, r))
               for l, r in product(range(2), repeat=2)
               for i, j, z in path_options(harder, l, r))

# If each two-letter path can simulate a single edge at imbalance zero
# without increasing endpoint usage, arbitrary adjacent pairs can be
# deleted. Conversely any coloring of the shortened core lifts, pair by
# pair. Thus only empty, A and B paths need be searched, at ALL lengths.
for w in ("AA", "AB", "BA", "BB"):
    assert dominates(w, "")
    print("two-site edge simulation", w,
          [next((a,b,z) for a,b,z in path_options(w,l,r)
                if z == 0 and a <= (l == r) and b <= (l == r))
           for l,r in product(range(2), repeat=2)])
alphabet = ("", "A", "B")

# Suppressing degree-two vertices from a noncycle core gives a bridgeless
# loopless cubic multigraph (a loop would leave only a bridge at its vertex).
# Mark the edge containing the root and retain the root as an extra junction.
def kernels(n):
    rem = [3]*n
    edges = []
    bins = defaultdict(list)
    def rec(i):
        if i == n:
            g = nx.Graph()
            g.add_nodes_from(range(n))
            g.add_edges_from((u,v,{"m":m}) for u,v,m in edges)
            if not nx.is_connected(g) or any(g[u][v]["m"] == 1 for u,v in nx.bridges(g)):
                return
            key = tuple(sorted(m for u,v,m in edges))
            if not any(nx.is_isomorphic(g,h,edge_match=lambda a,b:a["m"]==b["m"])
                       for h in bins[key]):
                bins[key].append(g)
            return
        for js in combinations_with_replacement(range(i+1,n),rem[i]):
            cnt = Counter(js)
            if any(rem[j] < c for j,c in cnt.items()):
                continue
            for j,c in cnt.items():
                rem[j] -= c
                edges.append((i,j,c))
            rec(i+1)
            for j,c in cnt.items():
                rem[j] += c
                edges.pop()
    rec(0)
    return [g for gs in bins.values() for g in gs]

def rooted_skeletons(g):
    n = len(g)
    autom = list(nx.isomorphism.GraphMatcher(
        g,g,edge_match=lambda a,b:a["m"]==b["m"]).isomorphisms_iter())
    unseen = {tuple(sorted(e)) for e in g.edges()}
    while unseen:
        u,v = min(unseen)
        unseen -= {tuple(sorted((p[u],p[v]))) for p in autom}
        edges = [(a,b) for a,b,d in g.edges(data=True)
                 for _ in range(d["m"]-int({a,b}=={u,v}))]
        yield sorted(edges + [(u,n),(v,n)])

# Each packed bit stands for one of the 3^m assignments of reduced paths.
# The low ternary digit belongs to the first edge. DP keeps only the used
# junction incidences still relevant and the exact sum of half-imbalances.
def evaluate(n, edges):
    m = len(edges)
    root = 1 << n
    future = [root]*(m+1)
    for k in reversed(range(m)):
        u,v = edges[k]
        future[k] = future[k+1] | (1 << u) | (1 << v)
    S, F = defaultdict(int), defaultdict(int)
    for x0 in range(1 << n):
        x = root | x0
        dp = {(0, x0.bit_count()-n//2): 1}
        stride = 1
        for k,(u,v) in enumerate(edges):
            l,r = (x >> u)&1, (x >> v)&1
            keep = future[k+1]
            new = defaultdict(int)
            for d,w in enumerate(alphabet):
                opts = [((a << u)|(b << v),z) for a,b,z in path_options(w,l,r)]
                for (used,j),old in dp.items():
                    shifted = old << (d*stride)
                    for need,z in opts:
                        if not need & used:
                            new[((need|used)&keep,j+z)] |= shifted
            dp = new
            stride *= 3
        for (used,j),bits in dp.items():
            S[1+2*j] |= bits
            if not used & root:
                F[1+2*j] |= bits
    allbits = (1 << (3**m))-1
    assert sum(0 for _ in ()) == 0
    legal = 0
    for bits in S.values():
        legal |= bits
    assert legal == allbits
    a,b = S[1],F[-1]
    bad = allbits & ~(a|b)
    stat = ((a & ~b).bit_count(), (b & ~a).bit_count(),
            (a & b).bit_count(), bad.bit_count())
    examples = []
    while bad and len(examples) < 6:
        bit = bad & -bad
        i = bit.bit_length()-1
        ws = tuple(alphabet[(i//(3**k))%3] or "." for k in range(m))
        bare = [e for e,w in zip(edges,ws) if w == "."]
        sig = (sorted(j for j,bs in S.items() if bs & bit),
               sorted(j for j,bs in F.items() if bs & bit))
        examples.append((ws, len(bare)==len(set(bare)), sig))
        bad -= bit
    return stat,examples

started = monotonic()
for n in (2,4,6):
    gs = kernels(n)
    totals = [0]*4
    skels = 0
    failures = 0
    for g in gs:
        for edges in rooted_skeletons(g):
            st, ex = evaluate(n, edges)
            totals = [a+b for a,b in zip(totals,st)]
            skels += 1
            if ex:
                failures += 1
                if failures <= 6:
                    print("FAIL kernel edges (root is",n,")", edges,
                          "counts",st,"examples (words,simple,S/F)",ex,flush=True)
    print("cubic junctions",n,"unrooted kernels",len(gs),"edge-rooted kernels",skels,
          "reduced layouts",sum(totals),
          "1-in-S only, -1-in-F only, both, neither",totals,
          "failing kernels",failures,"seconds",round(monotonic()-started,1),flush=True)
```
