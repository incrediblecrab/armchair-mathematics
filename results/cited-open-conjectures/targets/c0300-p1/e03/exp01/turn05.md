```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import networkx as nx

# Complete the compressed-witness search from turn 4. Every tight core
# contains a spanning edge-minimal tight core. Its extra edges form a
# matching on the degree-two vertices, since the minimum degree is two.
def g6(s):
    return nx.from_graph6_bytes(s.encode("ascii"))

T = g6("G]`H?c")
minimal = {
    8: [T],
    16: [g6(s) for s in ("OUOh?cH@?C_D_?O?_A??H",
                          "OUOh?cH@?C_E_?O?_@??H",
                          "OcP`_oG@GC?H?H?ES???E")]
        + [nx.disjoint_union(T,T)]
}

def matchings(ports):
    if not ports:
        yield ()
        return
    s, *rest = ports
    yield from matchings(rest)
    for i,r in enumerate(rest):
        for M in matchings(rest[:i]+rest[i+1:]):
            yield ((s,r),)+M

def cores(k):
    reps = {}
    for F in minimal[k]:
        for M in matchings([v for v in F if F.degree(v)==2]):
            if any(F.has_edge(i,j) for i,j in M):
                continue
            H = F.copy()
            H.add_edges_from(M)
            if sum(d==2 for _,d in H.degree()) < 2:
                continue
            if any(nx.triangles(H).values()) or not nx.check_planarity(H)[0]:
                continue
            key = (len(M), H.number_of_edges(), nx.number_connected_components(H),
                   tuple(sorted((d, sum(H.degree(y)==2 for y in H[v]))
                                for v,d in H.degree())))
            bucket = reps.setdefault(key,[])
            if not any(nx.is_isomorphic(H,J) for J in bucket):
                bucket.append(H)
    return [H for bucket in reps.values() for H in bucket]

def mis(H):
    adj = [sum(1<<j for j in H[i]) for i in range(len(H))]
    @lru_cache(None)
    def f(M):
        if not M:
            return 0
        T = M
        while T:
            b = T & -T
            T ^= b
            v = b.bit_length()-1
            if (adj[v]&M).bit_count() <= 1:
                return 1+f(M & ~(b|adj[v]))
        b = M & -M
        return max(f(M^b),1+f(M & ~(b|adj[b.bit_length()-1])))
    return adj,f

def certify(G,u,v):
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    assert max(dict(G.degree()).values()) <= 3 and G.has_edge(u,v)
    sets = list(nx.find_cliques(nx.complement(G)))
    I = max(sets,key=lambda J:len(J)+(u in J)+(v in J))
    W,A = len(G)+2,len(I)+(u in I)+(v in I)
    assert 3*W>8*A
    print("HIT", {"edges":sorted(tuple(sorted(e)) for e in G.edges()),
                  "doubled":(u,v),"alpha":max(map(len,sets)),"W":W,"A":A,
                  "D":3*W-8*A,"max_weight_set":sorted(I)},flush=True)

def search(k):
    lib = cores(k)
    print("core order",k,"representatives by number of free ports",
          dict(sorted(Counter(sum(d==2 for _,d in H.degree()) for H in lib).items())),
          flush=True)
    stats1,stats4 = Counter(),Counter()
    for H in lib:
        adj,f = mis(H)
        V = (1<<k)-1
        b = f(V)
        assert 8*b==3*k
        P = [s for s in H if H.degree(s)==2]

        # Order k+1: remove an always-selected other neighbor x of u.
        # The second deletion inequality forces x to have three neighbors.
        for S in combinations(P,3):
            M = sum(1<<s for s in S)
            if any(adj[s]&M for s in S):
                continue
            G = H.copy()
            G.add_edges_from((k,s) for s in S)
            if not nx.check_planarity(G)[0]:
                continue
            stats1["planar triples"] += 1
            first = f(V^M)
            assert first == b
            for u in S:
                for v in H[u]:
                    if H.degree(v)!=3 or adj[v]&M != 1<<u:
                        continue
                    second = f(V & ~(M | adj[v] | (1<<v)))
                    stats1[("eligible pairs, deletion drop",b-second)] += 1
                    if second<=b-2:
                        certify(G,u,v)
                        return True

        # Order k+4: restore u and its claw leaves v,p,q to H=C-N[u].
        # For a fixed subset of leaves the remaining optimum is exactly f
        # on H minus their external neighbors. The branch selecting u has
        # weight b+2. Only {v,p}, {v,q}, {v,p,q} can beat that branch.
        options = [sum(1<<s for s in R) for d in range(3)
                   for R in combinations(P,d)
                   if d<2 or not H.has_edge(*R)]
        for Bv in options:
            if Bv.bit_count()!=2:
                continue
            others = [B for B in options if not B&Bv]
            for i,Bp in enumerate(others):
                for Bq in others[i:]:
                    if Bp&Bq:
                        continue
                    stats4["claw assignments"] += 1
                    if (f(V & ~(Bv|Bp)) >= b or f(V & ~(Bv|Bq)) >= b
                        or f(V & ~(Bv|Bp|Bq)) >= b-1):
                        continue
                    stats4["pass exact weighted test before planarity"] += 1
                    u,v,p,q = range(k,k+4)
                    G = H.copy()
                    G.add_edges_from([(u,v),(u,p),(u,q)])
                    for leaf,B in ((v,Bv),(p,Bp),(q,Bq)):
                        G.add_edges_from((leaf,s) for s in P if B&(1<<s))
                    if nx.check_planarity(G)[0]:
                        certify(G,u,v)
                        return True
        f.cache_clear()
    print("compressed order",k+1,dict(stats1),flush=True)
    print("compressed order",k+4,dict(stats4),flush=True)
    return False

if not search(8):
    search(16)
```
