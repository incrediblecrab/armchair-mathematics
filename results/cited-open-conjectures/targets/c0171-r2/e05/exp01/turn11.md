```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import isqrt
import networkx as nx
import sympy as sp

# Stress-test the deletion screen on actual high-rank kernels. The blocks
# below have only one or two cyclic deletion changes to check despite having
# thousands of nonbridges. Some pass even S > p+Delta-5.
A, B = 16, 64
D = B+1
M = 10**20

@lru_cache(None)
def inv(z):
    x = isqrt(M*M//z)
    return x, x + (x*x*z != M*M)

def sign(C, const=0):
    lo = hi = const*M
    for z, m in C.items():
        a,b = inv(z)
        lo += m*(a if m>=0 else b)
        hi += m*(b if m>=0 else a)
    if lo>0: return 1
    if hi<0: return -1
    if lo==hi: return 0
    return int(sp.sign(sp.simplify(const+sum(m/sp.sqrt(z) for z,m in C.items()))))

def expr(C):
    return sp.simplify(sum(m/sp.sqrt(z) for z,m in C.items()))

# Every hub has B neighbors of degree A and one bridge neighbor of degree z.
# Every vertex across the bipartition has A hub neighbors of degree D.
def deletion(z):
    C = Counter()
    C[A*D] -= 1
    for d,w,m in ((D,A,B-1),(D,z,1),(A,D,A-1)):
        C[(d-1)*w] += m
        C[d*w] -= m
    return C

delta = {z:sign(deletion(z)) for z in (1,2,D)}
for z,v in delta.items():
    print("bridge-neighbor degree",z,"actual cyclic deletion change",
          expr(deletion(z)),"sign",v)

def pair_counts(t,L,bridges):
    p = t*A-2*(t-1)
    pairs = Counter({(A,D):t*A*B})
    if L==1:
        pairs[1,D] += p
    else:
        pairs[1,2] += p
        pairs[2,D] += p
        pairs[2,2] += (L-2)*p
    for length in bridges:
        if length==1:
            pairs[D,D] += 1
        else:
            pairs[2,D] += 2
            pairs[2,2] += length-2
    return +pairs

def terms(pairs):
    C = Counter()
    for (a,b),m in pairs.items():
        C[a*b] += m
    return C

def order(t,L,bridges):
    return t*(A+B)+(t*A-2*(t-1))*L+sum(j-1 for j in bridges)

def graph(t,L,bridges,compressed):
    # Chain t copies of K_(A,B). Reserve a distinct hub for each incident
    # connector. Every unreserved hub receives one pendant path of length L.
    G = nx.Graph()
    mult = []
    def new(m=1):
        u = len(mult)
        mult.append(m)
        G.add_node(u)
        return u
    prev = None
    for i in range(t):
        left = new() if i else None
        right = new() if i<t-1 else None
        ports = [u for u in (left,right) if u is not None]
        a = A-len(ports)
        am = [a-1,1] if compressed else [1]*a
        bm = [B-1,1] if compressed else [1]*B
        ordinary = [new(m) for m in am]
        low = [new(m) for m in bm]
        G.add_edges_from(product(ports+ordinary,low))
        for u,m in zip(ordinary,am):
            for _ in range(L):
                v = new(m)
                G.add_edge(u,v)
                u = v
        if left is not None:
            u = prev
            for _ in range(bridges[i-1]-1):
                v = new()
                G.add_edge(u,v)
                u = v
            G.add_edge(u,left)
        prev = right
    return G,mult

def eccentricities(t,L,bridges):
    # Two representatives suffice in each twin class (ordinary hubs with
    # their entire arms, and low vertices). Folding discarded copies onto
    # retained ones retracts the full graph, preserving retained distances.
    # An automorphism fixing any retained source moves any target to a
    # retained copy; hence even the eccentricities are unchanged.
    G,mult = graph(t,L,bridges,True)
    H = Counter()
    for u,e in nx.eccentricity(G).items():
        H[e] += mult[u]
    assert sum(H.values())==order(t,L,bridges)
    return H

best = None
total = Counter()
for t in range(1,9):
    p = t*A-2*(t-1)
    k = t*A*B+p+t-1
    c = t*(A-1)*(B-1)
    stat = Counter()
    # Pendant lengths are common to all unreserved hubs; connector
    # lengths vary independently. Count ordered chains, not isomorphs.
    for pendant, *conn in product((1,2),repeat=t):
        zs = {1 if pendant==1 else 2}
        zs.update(D if j==1 else 2 for j in conn)
        if any(delta[z]<=0 for z in zs):
            stat["deletion rejected markings"] += 1
            continue
        C = terms(pair_counts(t,pendant,conn))
        threshold = max(p-2,D-2,p+D-5)
        if sign({z:-2*m for z,m in C.items()},order(t,pendant,conn)-threshold)<=0:
            stat["leaf rejected markings"] += 1
            continue
        stat["surviving markings"] += 1
        choices = [(1,) if l==1 else (2,3) for l in [pendant]+conn]
        for L,*lengths in product(*choices):
            pairs = pair_counts(t,L,lengths)
            C = terms(pairs)
            H = eccentricities(t,L,lengths)
            rad = min(H)
            stat["eccentricity tests"] += 1
            if sign(C,-rad)<0:
                G,_ = graph(t,L,lengths,False)
                ec = nx.eccentricity(G)
                assert min(ec.values())==rad
                print("VIOLATION: edges",sorted(G.edges()),"degree pairs",pairs,
                      "eccentricities in label order",[ec[i] for i in range(len(G))],
                      "exact R-rad",expr(C)-rad,flush=True)
                stat["violations"] += 1
            diff = C.copy()
            if best is not None:
                diff.subtract(best[0])
            if best is None or sign(diff,best[1]-rad)<0:
                best = (C,rad,t,L,tuple(lengths),pairs,H)
    total.update(stat)
    print("k,c,p,Delta =",k,c,p,D,dict(stat),flush=True)

print("totals",dict(total))
if best is not None:
    C,rad,t,L,lengths,pairs,H = best
    G,_ = graph(t,L,lengths,False)
    actual = Counter(tuple(sorted((G.degree(u),G.degree(v)))) for u,v in G.edges())
    assert actual==pairs and Counter(nx.eccentricity(G).values())==H
    print("least tested gap:",expr(C)-rad,"at t,L,connector lengths:",t,L,lengths)
    print("n,m,rad:",len(G),G.number_of_edges(),rad,
          "degree pairs:",dict(sorted(pairs.items())),
          "eccentricity histogram:",dict(sorted(H.items())))
```
