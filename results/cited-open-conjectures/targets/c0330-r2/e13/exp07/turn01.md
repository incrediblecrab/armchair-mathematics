```python
from itertools import combinations, islice
from collections import Counter
import networkx as nx
import numpy as np

# Project the three punctured templates onto the neighborhood B of a
# minimum-degree vertex a. U consists of the D nonneighbors of a.
# First pass: enumerate all rooted incidence profiles, leaving G[U] unknown.
n, s, k = 19, 4, 7
benchmark = 6 + 4*15 + (15 - 15//14)
budget = benchmark - 1
assert (benchmark, budget) == (80, 79)
print("benchmark, budget:", benchmark, budget, flush=True)

# Degree 4 forces universal neighbors; a universal costs 18+sat(18,K3 v P7)=80.
# Degree >=9 costs too much. At minimum degree 8 the degree-sum slack is 6;
# repairing a nonedge at a needs three other centers of degree >=10 and
# a fourth of degree >=9, costing at least 7 slack.
#
# For d=5,6,7 we may take the independent triple a,b,c with all degrees <=8:
# sum(deg(U)) <= 2*(79-d-6)-4*D. This bounds the number of degree >=9
# vertices. At least six low vertices remain in U. They cannot be a clique:
# each already has four neighbors in B.
atlas = nx.graph_atlas_g()
for d in (5, 6, 7):
    D = 18-d
    low = D - (2*(budget-d-6)-4*D-d*D)//(9-d)
    assert low >= 6
    print("minimum degree", d, "guaranteed low vertices in U:", low, flush=True)
    stats = Counter()
    survivors = Counter()
    worst = []

    for gid, H in enumerate(atlas):
        if len(H) != d:
            continue
        q = H.number_of_edges()
        J0 = budget-d-q-4*D  # max e(G[U]) before incidence excess
        excess_limit = min(J0, 2*J0-(d-4)*D)
        if q < 6 or excess_limit < 0:
            continue
        allB = (1 << d)-1
        adj = [sum(1 << v for v in H[u]) for u in range(d)]
        omega = [0]*(1 << d)
        for mask in range(1, 1 << d):
            bit = mask & -mask
            v = bit.bit_length()-1
            rest = mask ^ bit
            omega[mask] = max(omega[rest], 1+omega[rest & adj[v]])
        C4 = [m for m in range(1 << d) if m.bit_count()==4 and omega[m]==4]
        if not C4:
            continue
        # Every a-u nonedge must have a common K4 before addition.
        types = sorted((m for m in range(1 << d) if omega[m] >= 4),
                       key=lambda m: (-m.bit_count(), m))
        t = len(types)
        sizes = np.array([m.bit_count() for m in types], dtype=np.int32)
        cost = sizes-4
        inc = np.array([[(m >> v) & 1 for v in range(d)] for m in types],
                       dtype=np.int32)
        sees = np.array([[int(m&C==C) for C in C4] for m in types],
                        dtype=np.int32)
        z = np.array([sum(adj[v]&C==C for v in range(d)) for C in C4])
        # If u misses v in B, a common K4 needs at least cut[u,v] neighbors
        # of u in U seeing v. Summing over u missing v counts distinct edges.
        cut = np.array([[0 if m>>v&1 else 4-omega[m & adj[v]]
                         for v in range(d)] for m in types], dtype=np.int32)
        degree_floor = np.maximum(d-sizes, cut.max(axis=1))
        inside = np.zeros(d, dtype=np.int32)
        tests = []
        for v,w in combinations(range(d),2):
            if adj[v] >> w & 1:
                continue
            h = omega[adj[v] & adj[w]]
            if h >= 3:  # a can be the fourth common neighbor
                continue
            h = 4-h
            tests.append((v,w,h))
            inside[v] = max(inside[v], h*(h-1)//2)
            inside[w] = max(inside[w], h*(h-1)//2)

        # Unordered U, one representative B from the atlas. B automorphisms
        # can still identify distinct profiles; counts below are not host counts.
        def profiles(i, left, ex, counts):
            if i == t-1:
                if cost_list[i]*left <= ex:
                    yield tuple(counts+[left])
                return
            c = cost_list[i]
            for a in range(min(left, ex//c if c else left)+1):
                counts.append(a)
                yield from profiles(i+1, left-a, ex-c*a, counts)
                counts.pop()

        cost_list = cost.tolist()
        gen = profiles(0,D,excess_limit,[])
        single = 0
        while batch := list(islice(gen,4096)):
            P = np.asarray(batch, dtype=np.int32)
            stats["profiles"] += len(P)
            cap = J0-P@cost
            L = P@inc
            ok = np.ones(len(P),dtype=bool)
            for v in range(d):
                ok &= 1+len(H[v])+L[:,v] >= d
                ok &= 1+len(H[v])+L[:,v] < 18  # no universal vertex
            ok &= (P@cut+inside <= cap[:,None]).all(axis=1)
            for v,w,h in tests:
                ok &= P@(inc[:,v]*inc[:,w]) >= h
            P,cap = P[ok],cap[ok]
            stats["after B cuts"] += len(P)
            if not len(P):
                continue
            # For a low b, both endpoints of ab are consecutive path vertices.
            # A B-center C must see a, b and five others: at least 6-z[C]
            # vertices in U see C. If no C works for type T, a repair of
            # a vertex of type T requires that vertex to center (degree >=9).
            usable = (P@sees + z >= 6).astype(np.int32)
            path_role = usable@sees.T > 0
            floor = np.maximum(degree_floor[None,:],
                               np.where(path_role,0,9-sizes))
            ok = (P*floor).sum(axis=1) <= 2*cap
            ok &= (P*((floor+sizes <= 8) & path_role)).sum(axis=1) >= low
            P,cap = P[ok],cap[ok]
            stats["after root path roles"] += len(P)
            if not len(P):
                continue
            # Distinct types with no shared four-clique force a path of
            # length <=2 in J between any two of their vertices. Bound e(J)
            # from the resulting forced connected components.
            conflicts = [sum(1<<j for j,y in enumerate(types)
                             if omega[x&y]<4) for x in types]
            masks = (P>0) @ np.array([1<<j for j in range(t)],dtype=np.int64)
            for mask0 in np.unique(masks):
                mask = int(mask0)
                comps = []
                while mask:
                    S = mask & -mask
                    todo = S
                    while todo:
                        bit = todo & -todo
                        todo ^= bit
                        new = conflicts[bit.bit_length()-1] & mask & ~S
                        S |= new
                        todo |= new
                    mask ^= S
                    if S.bit_count()>1:
                        comps.append(S)
                ix = masks==mask0
                forced = np.zeros(t,dtype=np.int32)
                for S in comps:
                    for j in range(t):
                        if S>>j&1:
                            forced[j]=1
                single += np.count_nonzero(P[ix]@forced-len(comps) <= cap[ix])
        if single:
            survivors[(q,len(C4))] += single
            worst.append((single,gid,q,len(C4)))
    print("stage counts:",dict(stats))
    print("after component bound:",sum(survivors.values()),
          "by (e(B), #K4):",sorted(survivors.items()))
    print("surviving atlas graphs:",len(worst),
          "largest (profiles, atlas_id, e(B), #K4):",sorted(worst,reverse=True)[:12],
          flush=True)
```
