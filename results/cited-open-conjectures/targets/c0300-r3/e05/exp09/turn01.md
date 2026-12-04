```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from time import monotonic
import networkx as nx

start = monotonic()
stage = ""
def clock():
    if monotonic() - start > 275:
        raise TimeoutError(stage)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def edges(A):
    return [(v, w) for v, m in enumerate(A) for w in bits(m >> (v+1))
            for w in [w+v+1]]

def graph(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from(edges(A))
    return G

def induced(A, vs):
    return tuple(sum(1 << j for j, w in enumerate(vs) if A[v] >> w & 1)
                 for v in vs)

def components(A):
    left = (1 << len(A)) - 1
    while left:
        todo = left & -left
        part = todo
        while todo:
            b = todo & -todo
            todo ^= b
            new = A[b.bit_length()-1] & left & ~part
            todo |= new
            part |= new
        left ^= part
        yield tuple(bits(part))

try:
    import pynauty
    def key(A):
        return pynauty.certificate(pynauty.Graph(len(A), adjacency_dict={
            v: list(bits(m)) for v, m in enumerate(A)}))
except ImportError:
    try:
        import igraph as ig
        def key(A):
            G = ig.Graph(n=len(A), edges=edges(A))
            C = G.permute_vertices(G.canonical_permutation())
            return len(A), tuple(sorted(tuple(sorted(e)) for e in C.get_edgelist()))
    except ImportError:
        @lru_cache(maxsize=24000)
        def connected_key(A):
            N = [tuple(bits(m)) for m in A]
            n = len(A)
            def canon(c):
                while True:
                    sig = [(c[i], tuple(sorted(c[j] for j in N[i]))) for i in range(n)]
                    ids = {x:i for i, x in enumerate(sorted(set(sig)))}
                    nc = [ids[x] for x in sig]
                    if len(ids) == len(set(c)):
                        c = nc
                        break
                    c = nc
                if len(ids) == n:
                    out = [0]*n
                    for i in range(n):
                        out[c[i]] = sum(1 << c[j] for j in N[i])
                    return tuple(out)
                cells = [[] for _ in ids]
                for i, x in enumerate(c):
                    cells[x].append(i)
                cell = min((z for z in cells if len(z)>1), key=len)
                ans = None
                tried = []
                for i in cell:
                    if any(not ((A[i]^A[j]) & ~((1<<i)|(1<<j))) for j in tried):
                        continue
                    tried.append(i)
                    cc = c.copy()
                    cc[i] = n
                    val = canon(cc)
                    if ans is None or val < ans:
                        ans = val
                return ans
            return canon([len(z) for z in N])
        def key(A):
            cs = list(components(A))
            if len(cs) == 1:
                return (connected_key(A),)
            return tuple(sorted(connected_key(induced(A, v)) for v in cs))

def ksets(A, available, k):
    if k == 0:
        yield 0
        return
    while available.bit_count() >= k:
        b = available & -available
        available ^= b
        for t in ksets(A, available & ~A[b.bit_length()-1], k-1):
            yield t | b

def slots(A):
    return sum(3-m.bit_count() for m in A)

def extend(A, groups):
    # The new center has one new leaf for each attachment mask.
    n = len(A)
    out = list(A) + [sum(1 << (n+1+i) for i in range(len(groups)))]
    for i, s in enumerate(groups):
        out.append((1<<n) | s)
        for v in bits(s):
            out[v] |= 1 << (n+1+i)
    return tuple(out)

def mask_options(A, free, minimum):
    if minimum == 0:
        yield 0
    if minimum <= 1:
        yield from (1 << v for v in free)
    for v, w in combinations(free, 2):
        if not (A[v] >> w & 1):
            yield (1 << v) | (1 << w)

@lru_cache(None)
def cores(n, a):
    # All graphs with alpha <= a and no cubic component. Removing a
    # closed neighborhood cannot create a cubic component.
    global stage
    if n < 0 or a < 0 or 3*n > 8*a:
        return ()
    if n == 0:
        return ((),)
    result, seen = [], set()
    for d in range(3):
        for hi, H in enumerate(cores(n-d-1, a-1)):
            stage = ("generation", n, a, d, hi, len(result))
            clock()
            h = len(H)
            deg = [m.bit_count() for m in H]
            free = [i for i in range(h) if deg[i] < 3]
            must = sum(1<<i for i in range(h) if deg[i] < d)
            twice = sum(1<<i for i in range(h) if deg[i]+1 < d)
            if d == 0:
                choices = [()]
            elif d == 1:
                choices = [(s,) for s in mask_options(H, free, 0) if not (must & ~s)]
            else:
                F = sum(1<<i for i in free)
                traces = set(m & F for m in ksets(H, (1<<h)-1, a-1))
                if 0 in traces:
                    continue
                single_slot = sum(1<<i for i in free if deg[i] == 2)
                opts = list(mask_options(H, free, 1))
                hit = {}
                for s in opts:
                    hit[s] = sum(1<<i for i, t in enumerate(traces) if t & s)
                full = (1<<len(traces))-1
                choices = ((s,t) for s,t in combinations_with_replacement(opts,2)
                           if not (s&t&single_slot) and not (twice & ~(s&t))
                           and not (must & ~(s|t)) and (hit[s]|hit[t]) == full)
            for groups in choices:
                A = extend(H, groups)
                if n == 24 and slots(A) < 6:
                    continue
                # Choose a minimum-degree center with minimum neighbor-degree sum.
                center_score = sum(1+s.bit_count() for s in groups)
                if any(m.bit_count() == d and
                       sum(A[j].bit_count() for j in bits(m)) < center_score for m in A):
                    continue
                K = key(A)
                if K in seen:
                    continue
                seen.add(K)
                if d == 0 or nx.check_planarity(graph(A))[0]:
                    result.append(A)
    print("noncubic-component census", n, a, len(result), flush=True)
    return tuple(result)

def tight_cubic(n):
    a = 3*n//8
    seen, ans = set(), []
    for H in cores(n-4,a-1):
        if slots(H) != 6:
            continue
        free = [i for i,m in enumerate(H) if m.bit_count()<3]
        opts = list(mask_options(H,free,2))
        for groups in combinations_with_replacement(opts,3):
            A = extend(H,groups)
            if any(m.bit_count()!=3 for m in A) or len(list(components(A)))!=1:
                continue
            K = key(A)
            if K in seen:
                continue
            seen.add(K)
            if nx.check_planarity(graph(A))[0] and next(ksets(A,(1<<n)-1,a+1),None) is None:
                ans.append(A)
    return ans

def union(parts):
    out = []
    for H in parts:
        shift = len(out)
        out.extend(m << shift for m in H)
    return tuple(out)

counts = Counter()
pair_candidates = []
def screen(A, tag):
    global stage
    if slots(A)<6:
        return
    stage = ("order-32 transversal filter",tag,dict(counts))
    clock()
    n = len(A)
    assert n == 24 and min(m.bit_count() for m in A)>=2
    free = [i for i,m in enumerate(A) if m.bit_count()==2]
    F = sum(1<<v for v in free)
    nine = list(ksets(A,(1<<n)-1,9))
    assert nine and next(ksets(A,(1<<n)-1,10),None) is None
    traces = set(t & F for t in nine)
    counts[tag,"residuals"] += 1
    if 0 in traces:
        counts[tag,"nine-set using only cubic vertices"] += 1
        return
    minimal = []
    for k in range(3,min(6,len(free)-3)+1):
        for vs in combinations(free,k):
            s = sum(1<<v for v in vs)
            if any(t & s == t for t in minimal):
                continue
            if all(t & s for t in traces):
                minimal.append(s)
    counts[tag,"minimal hitting sets eligible by size"] += len(minimal)
    G = graph(A)
    def planar_apices(*sets):
        T = G.copy()
        for i,s in enumerate(sets):
            T.add_edges_from((n+i,v) for v in bits(s))
        return nx.check_planarity(T)[0]
    facial = [s for s in minimal if planar_apices(s)]
    counts[tag,"cofacial minimal hitting sets"] += len(facial)
    pairs = [(s,t) for s,t in combinations(facial,2) if not s&t and planar_apices(s,t)]
    counts[tag,"jointly planar disjoint minimal pairs"] += len(pairs)
    if pairs:
        g6 = nx.to_graph6_bytes(G,header=False).strip().decode()
        pair_candidates.append((g6,pairs))
        print("SURVIVING RESIDUAL", g6, "pairs", pairs, flush=True)

try:
    small = {}
    for n in (8,16):
        small[n] = [A for A in cores(n,3*n//8) if len(list(components(A)))==1]
        small[n] += tight_cubic(n)
        print("connected tight",n,"(edges,slots)",
              sorted((sum(m.bit_count() for m in A)//2,slots(A)) for A in small[n]),flush=True)
    for H,J,K in combinations_with_replacement(small[8],3):
        screen(union((H,J,K)),"8+8+8")
    for H in small[8]:
        for J in small[16]:
            screen(union((H,J)),"8+16")
    print("DISCONNECTED COMPLETE",sorted(counts.items()),flush=True)
    for A in cores(24,9):
        if len(list(components(A)))==1:
            screen(A,"24")
    print("ALL RESIDUALS COMPLETE", sorted(counts.items()),flush=True)
    print("number requiring leaf-level attachment search",len(pair_candidates),flush=True)
except TimeoutError as e:
    print("PARTIAL ONLY",e,sorted(counts.items()),flush=True)
```
