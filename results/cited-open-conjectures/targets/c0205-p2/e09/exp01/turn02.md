```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def budget(T):
    # Orient an edge toward the endpoint that spends a-1, not 12-a.
    # Outdegree is at most one, so each tree has one root. For a fixed
    # root, minimize the spend transmitted by each feasible subtree.
    @lru_cache(None)
    def cost(v, parent):
        childsum = sum(cost(w, v) for w in T[v] if w != parent)
        if parent == -1:
            return 0 if childsum <= 10 else 100
        return min((a-1 for a in (3, 4, 5) if childsum + 12-a <= 10),
                   default=100)
    return any(cost(v, -1) == 0 for v in T)

def component_types():
    ordinary, marked = {}, {}
    for n in range(1, 15):  # largest possible tree; two other components remain
        trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
        for T in trees:
            if max(dict(T.degree()).values()) > 4:
                continue
            colors = nx.bipartite.color(T)
            if max(Counter(colors.values()).values()) > 8:
                continue
            ok = budget(T)
            @lru_cache(None)
            def branch(v, parent):
                return tuple(sorted(branch(w, v) for w in T[v] if w != parent))
            def fringe(v, *excluded):
                return tuple(sorted(branch(w, v) for w in T[v] if w not in excluded))
            for col in (0, 1):
                row = sorted(v for v in T if colors[v] == col)
                opp = sorted(v for v in T if colors[v] != col)
                pos = {w:i for i,w in enumerate(opp)}
                dims = len(row), len(opp)
                K = tuple(sum(1 << pos[w] for w in T[v]) for v in row)
                ordinary.setdefault((dims, min((branch(v,-1) for v in row), default=())),
                                    (K, len(opp), ok))
                for i, a in enumerate(row):
                    if T.degree(a) == 4:
                        continue
                    for u in T[a]:
                        for v in T[u]:
                            if v == a:
                                continue
                            for b in T[v]:
                                if b == u or T.degree(b) == 4:
                                    continue
                                # The ordered length-three spine and its four
                                # unordered branch collections are canonical.
                                key = (fringe(a,u), fringe(u,a,v),
                                       fringe(v,u,b), fringe(b,v))
                                marked.setdefault(key, (K,len(opp),ok,(i,pos[b])))
            branch.cache_clear()
    return ordinary, marked

@lru_cache(None)
def incidence(dx, inside, outside, q):
    # Feasibility in ONE mixed block for ONE proposed all-high witness.
    # Its q met low columns must all be met even after the endpoint x
    # is removed from U: expansion of U-x loses only the private high y.
    a = 1 + len(inside)
    sizes = (3,3,4,4,4,4,4)
    for j in range(3):
        b = 7-q-j
        if not 0 <= b <= 5:
            continue
        if b and b+3 > len(outside):
            continue  # these b low columns expand entirely outside U
        missed = set(range(j)) | set(range(2,2+b))
        g = nx.DiGraph()
        for i, d in enumerate((dx,) + inside + outside):
            g.add_node(i, demand=-d)
        for t, d in enumerate(sizes):
            met = t not in missed
            g.add_node(8+t, demand=d-int(met))
            if met:
                # The gate absorbs one unit and passes any excess on.
                g.add_node(15+t, demand=1)
                g.add_edge(15+t, 8+t, capacity=d-1)
            for i in range(8):
                if i < a and not met:
                    continue
                dest = 15+t if met and 0 < i < a else 8+t
                g.add_edge(i, dest, capacity=1)
        try:
            nx.network_simplex(g)
        except nx.NetworkXUnfeasible:
            continue
        return True
    return False

def supported(K, mark):
    margins = tuple(5-z.bit_count() for z in K)
    unions = [0]*256
    result = set()
    for U in range(1,256):
        z = U & -U
        N = unions[U] = unions[U^z] | K[z.bit_length()-1]
        a = U.bit_count()
        if not 3 <= a <= 5:
            continue
        q = a+3-N.bit_count()
        if not a-int(bool(U & (1<<mark[0]))) <= q <= 6:
            continue
        outside = tuple(sorted(margins[i] for i in bits(255^U)))
        for x in bits(U):
            private = K[x] & ~unions[U^(1<<x)]
            if private.bit_count() != 1:
                continue
            xy = x, private.bit_length()-1
            if xy == mark or xy in result:
                continue
            inside = tuple(sorted(margins[i] for i in bits(U^(1<<x))))
            if incidence(margins[x], inside, outside, q):
                result.add(xy)
    return result

ordinary, marked = component_types()
by_dim = defaultdict(list)
for K,c,ok in ordinary.values():
    by_dim[len(K),c].append((K,c,ok))
counts, coverage, cycle_coverage = Counter(), Counter(), Counter()
passed_shards = set()
joint_candidates = []
for key,(K,c,ok,mark) in marked.items():
    for d, first in by_dim.items():
        e = 8-len(K)-d[0], 8-c-d[1]
        if e < d or e not in by_dim:
            continue
        pairs = (combinations_with_replacement(first,2) if d == e
                 else product(first,by_dim[e]))
        for (P,cp,op),(Q,cq,oq) in pairs:
            counts["balanced_marked_forests_degree_at_most_four"] += 1
            if not (ok and op and oq):
                counts["excluded_by_spending_before_incidence"] += 1
                continue
            passed_shards.add(key)
            F = K + tuple(z<<c for z in P) + tuple(z<<(c+cp) for z in Q)
            x,y = mark
            H = list(F)
            H[x] |= 1<<y
            G = tuple(sum(1<<i for i in range(8) if H[i] & (1<<j)) for j in range(8))
            E = {(i,j) for i in range(8) for j in bits(F[i])}
            cycle = [(i,j) for i in bits(G[y] ^ (1<<x)) for j in bits(F[i] & F[x])]
            assert len(E) == 13 and len(cycle) == 1
            i,j = cycle[0]
            spine = {(x,j),(i,j),(i,y)}
            witnessed = supported(H,mark) | {(v,u) for u,v in supported(G,(y,x))}
            assert witnessed <= E
            coverage[len(witnessed)] += 1
            cycle_coverage[len(spine & witnessed)] += 1
            if witnessed == E:
                joint_candidates.append((tuple(H),mark))
print("forest enumeration:",dict(counts))
print("after spending:",sum(coverage.values()),"classes in",len(passed_shards),"marked tree shards")
print("individually supported heavy edges (out of 13):",sorted(coverage.items()))
print("individually supported spine edges (out of 3):",sorted(cycle_coverage.items()))
print("requiring common mixed-block search:",len(joint_candidates), joint_candidates[:10])
```
