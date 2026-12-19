```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, isqrt, lcm, prod
import networkx as nx

M = 9
Q = lcm(*range(1, 2*M + 1)) * 10**8
cap = 271 * Q // 1000  # Also find the minimum if it is at most 0.271.
wt = {p: isqrt(Q*Q // p) for p in range(1, (2*M)**2 + 1)}

def S_upper(a, b):
    # Upper bound on Q*(1/sqrt(a)-1/sqrt(b))**2.
    return Q//a + Q//b - 2*wt[a*b]

def options(t, k):
    if t == 'L':
        return [(3,)*i + (4,)*(k-i) for i in range(k+1)]
    return [(1,)*i + (2,)*j + (3,)*(k-i-j)
            for i in range((k if t == 'P' else 1)+1)
            for j in range(k-i+1)]

def expand(b, slots, lengths):
    adj = [[] for _ in range(b)]
    def vertex():
        adj.append([])
        return len(adj)-1
    def edge(u, v):
        adj[u].append(v)
        adj[v].append(u)
    for (t,u,v,k), bundle in zip(slots, lengths):
        assert len(bundle) == k
        for ell in bundle:
            end = vertex() if t == 'P' else v
            a = u
            for _ in range(ell-1):
                w = vertex()
                edge(a,w)
                a = w
            edge(a,end)
    return adj

def bfs(adj, s):
    d = [-1]*len(adj)
    d[s] = 0
    queue = [s]
    children = [0]*len(adj)
    for u in queue:
        for v in adj[u]:
            if d[v] < 0:
                d[v] = d[u]+1
                children[u] += 1
                queue.append(v)
    assert len(queue) == len(adj)
    return max(d), children.count(0) + int(children[s] == 1)

def orbit_count(sizes, group):
    total = 0
    for p in group:
        left = set(range(len(p)))
        fixed = 1
        while left:
            i = next(iter(left))
            fixed *= sizes[i]
            while i in left:
                left.remove(i)
                i = p[i]
        total += fixed
    assert total % len(group) == 0
    return total // len(group)

def radical_key(pairs, r):
    terms = defaultdict(Fraction)
    terms[1] = -r
    for (a,b), c in pairs.items():
        p = a*b
        h = max(i for i in range(1,isqrt(p)+1) if p % (i*i) == 0)
        t = p // (h*h)
        terms[t] += Fraction(c, h*t)
    return tuple(sorted((t,w) for t,w in terms.items() if w))

# Columns: kernels, length orbits, orbits certified above cap in bulk,
# orbits tested by all eccentricities, strict negative orbits.
stats = defaultdict(lambda: [0]*5)
near = {}

def test_kernel(m, b, slots, group, deg):
    row = stats[m]
    row[0] += 1
    sizes = [k+1 if t=='L' else comb(k+2,2) if t=='P' else 2*k+1
             for t,u,v,k in slots]
    ways = orbit_count(sizes, group)
    row[1] += ways
    leaves = sum(k for t,u,v,k in slots if t=='P')
    B = max(max(deg), leaves)-2
    SU = 0
    for t,u,v,k in slots:
        a, z = deg[u], (1 if t=='P' else deg[v])
        split = S_upper(a,2) + S_upper(2,z)
        SU += k * (split if t=='L' else max(split,S_upper(a,z)))

    # Any tree with l leaves gives n-2*rad >= l-2. A star on
    # Delta edges extends to a spanning tree with at least Delta leaves.
    if B*Q - SU <= 2*cap:
        shortest = [((3,)*k if t=='L' else (1,)*k if t=='P'
                     else (1,)+(2,)*(k-1)) for t,u,v,k in slots]
        g = expand(b, slots, shortest)
        # Subdivision cannot reduce the maximum attainable leaf count:
        # subdivide a tree edge, or attach the new vertices as a pendant path.
        B = max(B, max(bfs(g,s)[1] for s in range(b))-2)
    if B*Q - SU > 2*cap:
        row[2] += ways
        return

    choices = [options(t,k) for t,u,v,k in slots]
    assert list(map(len,choices)) == sizes
    tested = 0
    for code in product(*(range(n) for n in sizes)):
        if any(tuple(code[i] for i in p) < code for p in group):
            continue
        tested += 1
        lens = [v[i] for v,i in zip(choices,code)]
        g = expand(b,slots,lens)
        assert all(u not in ns and len(ns)==len(set(ns)) for u,ns in enumerate(g))
        ecc = [bfs(g,u)[0] for u in range(len(g))]
        r = min(ecc)
        edges = [(u,v) for u,ns in enumerate(g) for v in ns if u<v]
        pairs = Counter(tuple(sorted((len(g[u]),len(g[v])))) for u,v in edges)
        lo = sum(c*wt[a*b] for (a,b),c in pairs.items()) - r*Q
        hi = lo + sum(c for (a,b),c in pairs.items() if wt[a*b]**2*a*b < Q*Q)
        if lo < 0 <= hi:
            import sympy as sp
            negative = bool(sum(c/sp.sqrt(a*b) for (a,b),c in pairs.items()) < r)
        else:
            negative = hi < 0
        row[4] += int(negative)
        if lo <= cap:
            key = radical_key(pairs,r)
            if key not in near:
                near[key] = [0,lo,hi,(m,slots,lens,edges,ecc,dict(pairs))]
            rec = near[key]
            rec[0] += 1
            rec[1], rec[2] = max(lo,rec[1]), min(hi,rec[2])
    assert tested == ways
    row[3] += tested

# A branching kernel has b <= floor(2M/3) nonleaf vertices. Removing
# leaves and loops and merging parallel edges gives a connected simple
# support on those b vertices. P slots are bundles of pendant chains.
for H in nx.graph_atlas_g():
    b = len(H)
    if not 1 <= b <= 2*M//3 or not nx.is_connected(H):
        continue
    H = nx.convert_node_labels_to_integers(H)
    es = sorted(tuple(sorted(e)) for e in H.edges())
    s = len(es)
    if s > M:
        continue
    pos = ([(t,u,u) for t in ('P','L') for u in range(b)]
           + [('E',u,v) for u,v in es])
    index = {x:i for i,x in enumerate(pos)}
    aut = []
    for p in nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter():
        aut.append(tuple(index[t,min(p[u],p[v]),max(p[u],p[v])] for t,u,v in pos))
    for m in range(max(s,(3*b+1)//2), M+1):
        for extras in combinations_with_replacement(range(len(pos)), m-s):
            k = [0]*(2*b) + [1]*s
            for i in extras:
                k[i] += 1
            if 3*b + sum(k[:b]) > 2*m:
                continue
            deg = [k[u] + 2*k[b+u] for u in range(b)]
            for (u,v), mult in zip(es,k[2*b:]):
                deg[u] += mult
                deg[v] += mult
            if min(deg) < 3:
                continue
            k = tuple(k)
            stabilizer = []
            for p in aut:
                image = tuple(k[i] for i in p)
                if image < k:
                    break
                if image == k:
                    stabilizer.append(p)
            else:
                active = [i for i,x in enumerate(k) if x]
                sub = {j:i for i,j in enumerate(active)}
                group = {tuple(sub[p[i]] for i in active) for p in stabilizer}
                slots = [(*pos[i],k[i]) for i in active]
                test_kernel(m,b,slots,group,deg)

print("m kernels length_orbits bulk_above_cap exact_BFS strict_hits")
for m,row in sorted(stats.items()):
    assert row[1] == row[2]+row[3]
    print(m,*row)
print("totals", *(sum(row[i] for row in stats.values()) for i in range(5)))
print("cutoff", Fraction(cap,Q), "distinct gap expressions at/below cutoff",len(near))
if near:
    ordered = sorted(near.items(),key=lambda z:z[1][2])
    key,(count,lo,hi,witness) = ordered[0]
    assert hi <= cap and all(hi < z[1][1] for z in ordered[1:])
    print("minimum gap, as (radicand, coefficient):",key)
    print("minimizing length orbits:",count)
    print("witness: kernel edge count, slots, lengths, expanded edges, eccentricities, degree pairs:")
    print(witness)
```
