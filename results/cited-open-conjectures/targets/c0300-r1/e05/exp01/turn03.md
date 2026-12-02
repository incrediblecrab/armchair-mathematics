```python
import time, warnings
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

warnings.filterwarnings("ignore", message="The hashes produced.*")
deadline = time.monotonic() + 255
P = Fraction(3, 8)
T = [()] + [(i,) for i in range(5)] + [(i,(i+2)%5) for i in range(5)]

def clock():
    if time.monotonic() > deadline:
        raise TimeoutError

def patches(n):
    # Every connected patch has a spanning tree. Add the other edges in any
    # order; the five free vertices of the final patch stay free throughout.
    layer = [g for g in nx.nonisomorphic_trees(n) if max(dict(g.degree()).values()) <= 3]
    levels = []
    while layer:
        levels.append(layer)
        buckets = defaultdict(list)
        for h in layer:
            clock()
            free = [x for x in h if h.degree(x) <= 2]
            for a,b in combinations(free,2):
                if len(free) - (h.degree(a)==2) - (h.degree(b)==2) < 5:
                    continue
                if b in h[a] or any(x in h[b] for x in h[a]):
                    continue
                g = h.copy()
                g.add_edge(a,b)
                key = nx.weisfeiler_lehman_graph_hash(g)
                if any(nx.is_isomorphic(g,k) for k in buckets[key]):
                    continue
                if nx.check_planarity(g)[0]:
                    buckets[key].append(g)
        layer = [g for bucket in buckets.values() for g in bucket]
    return [h for layer in reversed(levels) for h in layer]

def canonical_cycle(p):
    j = p.index(min(p))
    return min(tuple(p[(j+d*i)%5] for i in range(5)) for d in (-1,1))

def caps(h):
    n = len(h)
    ports = sorted(x for x in h if h.degree(x) < 3)
    leaves = {x for x in h if h.degree(x) == 1}
    if len(ports) < 5 or len(leaves) > 5:
        return
    autos = None
    seen = set()
    for s in combinations(ports,5):
        if not leaves.issubset(s):
            continue
        if autos is None:
            autos = list(nx.isomorphism.GraphMatcher(h,h).isomorphisms_iter())
        if s != min(tuple(sorted(f[x] for x in s)) for f in autos):
            continue
        stab = [f for f in autos if set(f[x] for x in s)==set(s)]
        star = h.copy()
        star.add_edges_from((x,n) for x in s)
        planar,embedding = nx.check_planarity(star)
        if not planar:
            continue
        # A 3-connected star augmentation has a unique rotation up to reversal.
        # The degree test avoids computing connectivity when this cannot apply.
        if min(dict(star.degree()).values()) >= 3 and nx.node_connectivity(star) >= 3:
            orders = [canonical_cycle(tuple(embedding.neighbors_cw_order(n)))]
        else:
            orders = [(s[0],)+t for t in permutations(s[1:]) if t[0]<t[-1]]
        for p in orders:
            if p in seen:
                continue
            clock()
            seen.update(canonical_cycle(tuple(f[x] for x in p)) for f in stab)
            g = h.copy()
            g.add_edges_from((n+i,n+(i+1)%5) for i in range(5))
            g.add_edges_from((x,n+i) for i,x in enumerate(p))
            if nx.check_planarity(g)[0]:
                assert min(dict(g.degree()).values()) >= 2 and max(dict(g.degree()).values()) <= 3
                assert not any(nx.triangles(g).values())
                yield p,g

nbr = [1<<((i-1)%5) | 1<<((i+1)%5) for i in range(5)]
reach = [sum(1<<j for j in range(5) if nbr[j]&s) for s in range(32)]

def c5map(h,p):
    n = len(h)
    adj = [list(h[x]) for x in range(n)]
    dom = [31]*n
    for i,x in enumerate(p):
        dom[x] = nbr[i]
    def search(d,queue):
        while queue:
            x = queue.pop()
            allowed = reach[d[x]]
            for y in adj[x]:
                a = d[y]&allowed
                if not a:
                    return None
                if a != d[y]:
                    d[y] = a
                    queue.append(y)
        x = min((v for v in range(n) if d[v].bit_count()>1),
                key=lambda v:(d[v].bit_count(),-len(adj[v])),default=None)
        if x is None:
            return [z.bit_length()-1 for z in d]
        rem = d[x]
        while rem:
            b = rem & -rem
            rem ^= b
            a = d.copy()
            a[x] = b
            res = search(a,[x])
            if res is not None:
                return res
        return None
    return search(dom,list(p))

def integers(v):
    f = [Fraction(float(x)).limit_denominator(100000) for x in v]
    d = lcm(*(x.denominator for x in f))
    z = [int(x*d) for x in f]
    k = gcd(*z)
    assert k and min(z)>=0
    return [x//k for x in z]

def exact_lp(g):
    n = len(g)
    sets = sorted(sum(1<<x for x in s) for s in nx.find_cliques(nx.complement(g)))
    M = np.array([[(m>>x)&1 for x in range(n)] for m in sets],dtype=float)
    sol = linprog(-np.ones(n),A_ub=M,b_ub=np.ones(len(sets)),method="highs-ds")
    assert sol.success,sol.message
    w = integers(sol.x)
    k = integers(-sol.ineqlin.marginals)
    law = [(m,j) for m,j in zip(sets,k) if j]
    for m,j in law:
        assert all(not ((m>>a)&(m>>b)&1) for a,b in g.edges())
    hits = min(sum(j for m,j in law if m>>x&1) for x in g)
    A = max(sum(w[x] for x in g if m>>x&1) for m in sets)
    W = sum(w)
    assert A*sum(j for m,j in law) == W*hits
    return Fraction(W,A),w,W,A,law,max(m.bit_count() for m in sets)

def branch(h,p,w):
    n = len(h)
    adj = [sum(1<<y for y in h[x]) for x in range(n)]
    @lru_cache(None)
    def mw(s):
        if not s:
            return 0
        b = s & -s
        x = b.bit_length()-1
        return max(mw(s^b),w[x]+mw((s^b)&~adj[x]))
    full = (1<<n)-1
    return [sum(w[n+i] for i in t)+mw(full^sum(1<<p[i] for i in t)) for t in T]

best = None
try:
    for n in range(11,15):
        hist = Counter()
        changes = Counter()
        hom = productive = processed = 0
        hs = patches(n)
        print("PATCH LEVEL",n,"generated",len(hs),flush=True)
        for h in hs:
            clock()
            did = False
            qH = None
            for p,g in caps(h):
                did = True
                coloring = c5map(h,p)
                if coloring is not None:
                    coloring += list(range(5))
                    assert all((coloring[a]-coloring[b])%5 in (1,4) for a,b in g.edges())
                    # Pull back the five independent pairs. Uniform cap weights
                    # match this law, so this is the unrestricted LP optimum.
                    hist["5/2"] += 1
                    hom += 1
                    continue
                q,w,W,A,law,alpha = exact_lp(g)
                branches = branch(h,p,w)
                assert max(branches) == A
                hist[str(q)] += 1
                if 8*A < 3*W:
                    print("STRICT",dict(edges=sorted(g.edges()),cap_start=n,ports=p,
                          w=w,W=W,A=A,branches=branches),flush=True)
                    raise SystemExit
                if q > Fraction(5,2):
                    if qH is None:
                        qH = exact_lp(h)[0]
                    changes[(str(qH),str(q),alpha)] += 1
                    key = (qH<q, Fraction(n+5,alpha)<q, q, q-qH, -sum(j for m,j in law))
                    if best is None or key > best:
                        best = key
                        print("BENCHMARK",dict(H=sorted(tuple(sorted(e)) for e in h.edges()),
                              ports=p,cap_start=n,qH=str(qH),qG=str(q),alpha=alpha,
                              w=w,W=W,A=A,branches=branches,law=law),flush=True)
            productive += did
            processed += 1
        print("COMPLETE",n,"patches admitting min-degree-two cap",productive,
              "orbits by exact optimum",dict(hist),"C5 homomorphism",hom,
              "above 5/2 by (qH,qG,alpha)",dict(changes),flush=True)
except TimeoutError:
    print("INCOMPLETE",n,"whole patches processed",processed,
          "additional certified orbits",dict(hist),"C5 homomorphism",hom,
          "above 5/2",dict(changes),flush=True)
```
