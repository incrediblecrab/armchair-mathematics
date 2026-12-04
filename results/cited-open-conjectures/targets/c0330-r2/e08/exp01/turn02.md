```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

def bits(x):
    while x:
        a = x & -x
        yield a.bit_length() - 1
        x ^= a

def subs(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x

def add(g, u, v):
    g[u] |= 1 << v
    g[v] |= 1 << u

# Allowed labeled five-vertex residuals: every subgraph of every Q5.
pair = {p: 1 << j for j, p in enumerate(combinations(range(5), 2))}
ok = bytearray(1024)
for p in permutations(range(5)):
    path = sum(pair[tuple(sorted(e))] for e in zip(p, p[1:]))
    for z in subs(1023 ^ path):
        ok[z] = 1

def fits(edges):
    active = 0
    for e in edges:
        active |= e
    if active.bit_count() > 5:
        return False
    z = 0
    for e in edges:
        u = e & -e
        v = e ^ u
        z |= pair[((active & (u-1)).bit_count(), (active & (v-1)).bit_count())]
    return bool(ok[z])

def exact(g):
    n = len(g)
    full = (1 << n) - 1
    deg = [x.bit_count() for x in g]
    m = sum(deg) // 2
    assert min(deg) >= 1 and max(deg) == 7 and m >= 38
    loss = [7-d for d in deg]
    order = sorted(range(n), key=loss.__getitem__)
    target = False
    repaired = {}

    def visit(start, left, budget, R):
        nonlocal target
        if left:
            for j in range(start, n-left+1):
                u = order[j]
                if left * loss[u] > budget:
                    break
                cost = loss[u] + (g[u] & R).bit_count()
                if cost <= budget:
                    visit(j+1, left-1, budget-cost, R | (1 << u))
            return
        S = full ^ R
        edges = []
        while S:
            u = S & -S
            S ^= u
            nb = g[u.bit_length()-1] & S
            while nb:
                v = nb & -nb
                edges.append(u | v)
                nb ^= v
        assert len(edges) == 7-budget
        if not target and fits(edges):
            target = True
        for j, e in enumerate(edges):
            if e not in repaired and fits(edges[:j]+edges[j+1:]):
                repaired[e] = R

    # Before repair at most seven edges may remain. Enumerate exactly
    # the omissions satisfying this necessary bound.
    visit(0, 5, 42-m, 0)
    if not target and len(repaired) == m:
        witness = {}
        for e, R in repaired.items():
            S = full ^ R
            active = [u for u in bits(S)
                      if g[u] & S & ~(e if e & (1 << u) else 0)]
            five = (active + [u for u in bits(S) if u not in active])[:5]
            path = next(p for p in permutations(five)
                        if all(not (g[u] >> v & 1) or ((1 << u) | (1 << v)) == e
                               for u, v in zip(p, p[1:])))
            witness[tuple(bits(e))] = (tuple(bits(R)), path)
        print("SURVIVOR: n, F-edges, edge -> (omitted, host path)",
              n, sorted(witness), witness, flush=True)
    return m, target, len(repaired)

def assignments(H):
    # L marks neighbors of x crossing to a noncenter of B; C marks
    # those crossing to c. Each has at most one edge of each type.
    q = H.number_of_edges()
    active = sum(1 << u for u in H if H.degree(u))
    double = sum(1 << u for u in H if H.degree(u) >= 2)
    K = H.subgraph(list(bits(active)))
    images = []
    for f in nx.algorithms.isomorphism.GraphMatcher(K,K).isomorphisms_iter():
        im = [0]*128
        for z in range(1,128):
            a = z & -z
            u = a.bit_length()-1
            im[z] = im[z ^ a] | (1 << f.get(u,u))
        images.append(im)
    seen = set()
    for L in subs(active):
        for C in subs(active & (~L | double)):
            T = L.bit_count() + C.bit_count()
            if C.bit_count() > 3 or T < q+2 or (L,C) in seen:
                continue
            seen.update((f[L], f[C]) for f in images)
            stab = [f for f in images if f[L] == L and f[C] == C]
            yield L, C, T, stab

@lru_cache(None)
def partitions(z):
    if not z:
        return ((),)
    a = z & -z
    return tuple((a | y,) + rest for y in subs(z ^ a)
                 for rest in partitions(z ^ a ^ y))

cnt, contains, allpass = Counter(), Counter(), Counter()
peak = defaultdict(lambda: -1)
by_s, by_q = Counter(), Counter()

def record(Hbase, n, C, cross, BE, kind, expected, q):
    g = Hbase + [0]*(n-8)
    for u in bits(C):
        add(g, u, 8)
    for mask, v in cross:
        for u in bits(mask):
            add(g, u, v)
    for u,v in BE:
        add(g, u, v)
    m, has, r = exact(g)
    assert m == expected
    key = kind, m
    cnt[key] += 1
    contains[key] += has
    allpass[key] += (r == m)
    if not has:
        peak[key] = max(peak[key], r)
    by_s[kind,n-10] += 1
    by_q[kind,q] += 1

for H in nx.graph_atlas_g():
    q = H.number_of_edges()
    if len(H) != 7 or not 2 <= q <= 5:
        continue
    base = [0]*8
    for u,v in combinations(range(8),2):
        if not H.has_edge(u,v):
            add(base,u,v)
    for L,C,T,stab in assignments(H):
        for extra in (0,1):
            for d in range(1,8):
                # d star edges through c and, optionally, one edge uv off c.
                b = d+extra
                m = 28-q+b+T
                if m < 38 or d+C.bit_count() > 7:
                    continue
                assert d >= 4
                if extra:
                    # i endpoints of uv adjacent to c. Only u and v can
                    # receive noncenter cross edges in this branch.
                    for i in range(3):
                        n = 11+d-i
                        if n < 14:
                            continue
                        BE = ([(9,10)] + [(8,9+j) for j in range(i)]
                              + [(8,11+j) for j in range(d-i)])
                        seen = set()
                        for U in subs(L):
                            V = L ^ U
                            if U in seen:
                                continue
                            seen.update(f[U] for f in stab)
                            if i != 1:
                                seen.update(f[V] for f in stab)
                            if (U.bit_count()+1+(i >= 1) > 7 or
                                V.bit_count()+1+(i == 2) > 7):
                                continue
                            record(base,n,C,[(U,9),(V,10)],BE,"star+edge",m,q)
                else:
                    # Partition L by its B endpoint. A block either lands
                    # on a star leaf or accounts for one isolate of F[B].
                    seen = set()
                    for blocks in partitions(L):
                        for flags in range(1 << len(blocks)):
                            leaf = tuple(sorted(x for j,x in enumerate(blocks)
                                                if flags >> j & 1))
                            iso = tuple(sorted(x for j,x in enumerate(blocks)
                                               if not (flags >> j & 1)))
                            if len(leaf) > d or any(x.bit_count() > 6 for x in leaf):
                                continue
                            n = 9+d+len(iso)
                            if n < 14 or (leaf,iso) in seen:
                                continue
                            seen.update((tuple(sorted(f[x] for x in leaf)),
                                         tuple(sorted(f[x] for x in iso)))
                                        for f in stab)
                            BE = [(8,9+j) for j in range(d)]
                            cross = ([(x,9+j) for j,x in enumerate(leaf)] +
                                     [(x,9+d+j) for j,x in enumerate(iso)])
                            record(base,n,C,cross,BE,"star",m,q)

print("kind, m, rooted representatives, already contain target, "
      "max repaired if target-free, pass all repairs")
for key in sorted(cnt):
    print(*key, cnt[key], contains[key], peak[key], allpass[key])
print("representatives by (kind,s):", sorted(by_s.items()))
print("representatives by (kind,q):", sorted(by_q.items()))
```
