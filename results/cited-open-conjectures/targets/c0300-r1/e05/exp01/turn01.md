```python
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
deadline = start + 235
B = nx.Graph([(0,2),(0,3),(1,2),(1,3),(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)])
Ts = [()] + [(i,) for i in range(5)] + [(i,(i+2)%5) for i in range(5)]

def check_time():
    if time.monotonic() > deadline:
        raise TimeoutError

def children(level):
    buckets = defaultdict(list)
    for H in level:
        check_time()
        n = len(H)
        free = [v for v in H if H.degree(v) < 3]
        for k in range(1,4):
            for nbr in combinations(free,k):
                if any(H.has_edge(a,b) for a,b in combinations(nbr,2)):
                    continue
                G = H.copy()
                G.add_edges_from((n,v) for v in nbr)
                key = nx.weisfeiler_lehman_graph_hash(G)
                if any(nx.is_isomorphic(G,F) for F in buckets[key]):
                    continue
                if k == 1 or nx.check_planarity(G)[0]:
                    buckets[key].append(G)
    return [G for bucket in buckets.values() for G in bucket]

def cycle_key(p):
    j = p.index(min(p))
    return min(tuple(p[(j+d*i)%5] for i in range(5)) for d in (1,-1))

def caps(H):
    n = len(H)
    ports = sorted(v for v in H if H.degree(v) < 3)
    if len(ports) < 5:
        return
    # In the subdivided K4, no face meets both opposite subdivided edges.
    contacts = {v: {v} for v in range(8)}
    for comp in nx.connected_components(H.subgraph(range(8,n))):
        touched = {b for x in comp for b in H[x] if b < 8}
        contacts.update((x,touched) for x in comp)
    autos = None
    seen = set()
    for S in combinations(ports,5):
        touched = set.union(*(contacts[x] for x in S))
        if not (touched <= {4,5} or touched <= {6,7}):
            continue
        if autos is None:
            autos = list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
        for tail in permutations(S[1:]):
            p = (S[0],) + tail
            if tail[0] > tail[-1] or p in seen:
                continue
            check_time()
            seen.update(cycle_key(tuple(a[x] for x in p)) for a in autos)
            G = H.copy()
            G.add_edges_from((n+i,n+(i+1)%5) for i in range(5))
            G.add_edges_from((x,n+i) for i,x in enumerate(p))
            if nx.check_planarity(G)[0]:
                assert len(G) == n+5 and max(dict(G.degree()).values()) <= 3
                assert not any(nx.triangles(G).values())
                yield p,G

def integers(xs):
    fs = [Fraction(float(x)).limit_denominator(100000) for x in xs]
    d = lcm(*(x.denominator for x in fs))
    a = [int(x*d) for x in fs]
    g = gcd(*a)
    assert g > 0 and min(a) >= 0
    return [x//g for x in a]

def certify(H,p,G):
    n = len(H)
    N = len(G)
    sets = sorted(sum(1<<v for v in I) for I in nx.find_cliques(nx.complement(G)))
    M = np.array([[(m>>v)&1 for v in range(N)] for m in sets], dtype=float)
    # Scaling the branch maximum to 1 gives the equivalent unrestricted weight LP.
    sol = linprog(-np.ones(N), A_ub=M, b_ub=np.ones(len(sets)),
                  bounds=(0,None), method="highs-ds")
    assert sol.success, sol.message
    w = integers(sol.x)
    mult = integers(-sol.ineqlin.marginals)
    law = [(m,k) for m,k in zip(sets,mult) if k]
    for m,k in law:
        assert all(not ((m>>a)&(m>>b)&1) for a,b in G.edges())
    hits = [sum(k for m,k in law if m>>v&1) for v in range(N)]
    den = sum(k for m,k in law)
    adj = [sum(1<<v for v in H[x]) for x in range(n)]
    @lru_cache(None)
    def mw(mask):
        if not mask:
            return 0
        bit = mask & -mask
        x = bit.bit_length()-1
        rest = mask ^ bit
        return max(mw(rest),w[x]+mw(rest & ~adj[x]))
    full = (1<<n)-1
    branches = [sum(w[n+i] for i in T) + mw(full ^ sum(1<<p[i] for i in T))
                for T in Ts]
    A,W = max(branches),sum(w)
    assert A*den == W*min(hits), ("unverified LP",w,branches,law,hits)
    alpha = max(m.bit_count() for m in sets)
    return Fraction(W,A), alpha, dict(p=p, H=sorted(tuple(sorted(e)) for e in H.edges()),
        w=w, W=W, A=A, branches=branches, law=law, law_den=den, hits=hits)

level = [B]
stats = Counter()
completed = []
try:
    for n in range(9,17):
        level = children(level)
        print("generated patch order",n,"unlabelled connected patches containing B",len(level),flush=True)
        if n < 11:
            continue
        hist = Counter()
        productive = 0
        best_key = None
        for H in level:
            check_time()
            contributed = False
            for p,G in caps(H):
                q,alpha,cert = certify(H,p,G)
                hist[(str(q),alpha)] += 1
                stats[(n,str(q))] += 1
                contributed = True
                if q > Fraction(8,3):
                    print("STRICT",cert,"cap T order",Ts,flush=True)
                    raise SystemExit
                key = (sum(d==3 for _,d in G.degree()), -cert["law_den"])
                if best_key is None or key > best_key:
                    best_key,best = key,cert
            productive += contributed
        completed.append(n)
        print("COMPLETE",n,"patches admitting a cap",productive,
              "cap orbits by (chi_f,alpha)",dict(hist),flush=True)
        if best_key is not None:
            print("EXAMPLE",n,best,"cap T order",Ts,flush=True)
except TimeoutError:
    print("time budget reached; the unfinished level is not exhaustive")
print("completed patch orders",completed,"all certified counts",dict(stats),flush=True)
```
