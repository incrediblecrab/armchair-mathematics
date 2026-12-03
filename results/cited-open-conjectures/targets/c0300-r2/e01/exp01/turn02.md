```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, lcm
import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

# Independently count labeled cubic graphs by exposing all neighbors of
# one specified vertex. No edge between remaining vertices has been exposed.
@cache
def labeled(a, b, c):
    if not (a or b or c):
        return 1
    d = 3 if c else 2 if b else 1
    a, b, c = a - (d == 1), b - (d == 2), c - (d == 3)
    total = 0
    for i in range(min(a, d) + 1):
        for j in range(min(b, d-i) + 1):
            k = d-i-j
            if k <= c:
                total += (comb(a, i)*comb(b, j)*comb(c, k)
                          * labeled(a-i+j, b-j+k, c-k))
    return total

@cache
def connected_count(n):
    return labeled(0, 0, n) - sum(
        comb(n-1, k-1)*connected_count(k)*labeled(0, 0, n-k)
        for k in range(4, n, 2))

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def adj(n, E):
    A = [0]*n
    for u, v in E:
        A[u] |= 1 << v
        A[v] |= 1 << u
    return A

def edge(u, v):
    return (u, v) if u < v else (v, u)

def signature(A):
    profiles = []
    for u in range(len(A)):
        seen = front = 1 << u
        profile = []
        while front:
            hood = internal = 0
            for v in bits(front):
                hood |= A[v]
                internal += (front & A[v]).bit_count()
            profile.append((front.bit_count(), internal))
            front = hood & ~seen
            seen |= front
        profiles.append(tuple(profile))
    return tuple(sorted(profiles))

class Registry:
    def __init__(self):
        self.buckets = defaultdict(list)

    def insert(self, n, E, A):
        bucket = self.buckets[signature(A)]
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(sorted(E))
        if any(nx.is_isomorphic(G, H) for H in bucket):
            return None
        bucket.append(G)
        return G

def tri_edges(E, A):
    return [frozenset(((u,v), (u,w), (v,w)))
            for u,v in E for w in bits(A[u] & A[v]) if v < w]

def children(n, levels, planar):
    x, y = n-2, n-1
    for E in (planar if n == 16 else levels)[n-2]:
        A = adj(n-2, E)
        tris = tri_edges(E, A)
        for e, f in combinations(sorted(E), 2):
            if n == 16 and (not set(e).isdisjoint(f)
                            or any(t.isdisjoint((e,f)) for t in tris)):
                continue
            u,v = e
            a,b = f
            yield (E - {e,f}) | {(u,x),(v,x),(a,y),(b,y),(x,y)}
        if n == 16:
            continue
        for v in range(n-2):
            a,b,c = bits(A[v])
            yield ((E - {edge(v,b),edge(v,c)})
                   | {(b,x),(c,y),(v,x),(v,y),(x,y)})
    if n == 16:
        return
    if n-4 in levels:
        p,q,r,s = range(n-4,n)
        for E in levels[n-4]:
            for u,v in E:
                yield ((E-{(u,v)})
                       | {(u,p),(v,s),(p,q),(p,r),(q,r),(q,s),(r,s)})
    for k in levels:
        h = n-2-k
        if h < k or h not in levels:
            continue
        for i,E in enumerate(levels[k]):
            for H in levels[h][i if h == k else 0:]:
                F = frozenset((u+k,v+k) for u,v in H)
                for e in E:
                    for f in F:
                        u,v = e
                        a,b = f
                        yield ((E | F)-{e,f}) | {(u,x),(v,x),(a,y),(b,y),(x,y)}

def stable(A, avail, k):
    if k == 0:
        yield 0
        return
    while avail.bit_count() >= k:
        b = avail & -avail
        avail ^= b
        for s in stable(A, avail & ~A[b.bit_length()-1], k-1):
            yield s | b

def certificate(G, A):
    # Independent second enumeration, checking every vertex subset.
    ok = bytearray(1 << 16)
    ok[0] = 1
    S = []
    for s in range(1, 1 << 16):
        b = s & -s
        rest = s ^ b
        if ok[rest] and not (A[b.bit_length()-1] & rest):
            ok[s] = 1
            assert s.bit_count() <= 6
            if s.bit_count() == 6:
                S.append(s)
    assert S
    C = np.array([[(s >> i) & 1 for s in S] for i in range(16)])
    D = 8
    fit = milp(np.zeros(len(S)), integrality=np.ones(len(S)),
               bounds=Bounds(0, 8), constraints=LinearConstraint(C, 3, 3),
               options={"time_limit": 8})
    counts = [] if fit.x is None else [round(x) for x in fit.x]
    def valid(counts, D):
        return (len(counts) == len(S) and min(counts) >= 0 and sum(counts) == D
                and all(8*sum(a for s,a in zip(S,counts) if s & (1 << v)) == 3*D
                        for v in range(16)))
    if not valid(counts, D):
        fit = linprog(np.zeros(len(S)), A_eq=C, b_eq=np.full(16, 3/8),
                      method="highs-ds")
        assert fit.success
        p = [Fraction(float(x)).limit_denominator(10**6) for x in fit.x]
        D = lcm(*(x.denominator for x in p))
        counts = [int(x*D) for x in p]
    assert valid(counts,D)
    code = nx.to_graph6_bytes(G,header=False).strip()
    rebuilt = nx.from_graph6_bytes(code)
    assert {edge(u,v) for u,v in rebuilt.edges()} == set(G.edges())
    print("CERT", "graph6", repr(code.decode()), "number_of_maximum_sets", len(S),
          "denominator", D, "hex_mask:multiplicity",
          " ".join(f"{s:04x}:{a}" for s,a in zip(S,counts) if a), flush=True)

def tight(n, family):
    reg = Registry()
    count = Counter()
    for E in family:
        A = adj(n,E)
        ed = sorted(E)
        tris = tri_edges(E,A)
        for seq in combinations_with_replacement(ed,16-n):
            count["placements"] += 1
            if any(t.isdisjoint(seq) for t in tris):
                continue
            count["triangle_free"] += 1
            F = set(E)
            prev = {}
            for x,e in enumerate(seq,n):
                u,v = e
                p = prev.get(e,u)
                F.remove(edge(p,v))
                F.update((edge(p,x),edge(x,v)))
                prev[e] = x
            B = adj(16,F)
            if next(stable(B,65535,7),None) is not None:
                continue
            count["no_seven"] += 1
            G = reg.insert(16,F,B)
            if G is not None:
                assert nx.is_connected(G) and nx.is_planar(G)
                assert not tri_edges(F,B) and all(2 <= d <= 3 for _,d in G.degree())
                count["classes"] += 1
                certificate(G,B)
    print("SUBDIVISIONS", n, dict(count), flush=True)

K4 = frozenset(combinations(range(4),2))
levels = {4:[K4]}
planar = {4:[K4]}
for n in (6,8,10,12,14,16):
    reg = Registry()
    reps = []
    plane = []
    mass = 0
    for E in children(n,levels,planar):
        A = adj(n,E)
        G = reg.insert(n,E,A)
        if G is None:
            continue
        assert nx.is_connected(G) and all(a.bit_count() == 3 for a in A)
        reps.append(E)
        if n <= 14:
            aut = sum(1 for _ in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
            mass += factorial(n)//aut
        if nx.check_planarity(G)[0]:
            plane.append(E)
    if n <= 14:
        print("CORE MASS", n, "classes", len(reps), "sum(n!/|Aut|)", mass,
              "independent_labeled_count", connected_count(n),
              "planar_classes", len(plane), flush=True)
        assert mass == connected_count(n)
    else:
        # In a triangle-free cubic graph, deleting a cycle edge and smoothing
        # its endpoints gives a connected simple cubic parent on 14 vertices.
        print("TRIANGLE-FREE PLANAR CUBIC CLASSES", n, len(plane), flush=True)
    levels[n] = reps
    planar[n] = plane
    if n >= 12:
        tight(n,plane)
print("ALL EXACT CHECKS PASSED")
```
