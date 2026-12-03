```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from threading import Timer
from time import monotonic

import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Exhaust the order-ten projections of the proposed bases. Relabel columns
# so p is the identity and temporarily fill the diagonal. This preserves
# every off-diagonal arc. Any admissible sole-crossing rectangle has
# disjoint row and column index sets, so filling the diagonal preserves it.
# On a hit, strip the diagonal back to an edge-minimal expanding base.
n = 10
F = (1 << n)-1

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def positions(i,j):
    return i*n+j

def rectangle(X,Y):
    return sum(Y << (n*i) for i in bits(X))

@lru_cache(None)
def component_types(k):
    graphs = [nx.empty_graph(1)] if k == 1 else nx.nonisomorphic_trees(k)
    types = {}
    for G in graphs:
        color = nx.algorithms.bipartite.color(G)
        for flip in (0,1):
            c = {v:color[v]^flip for v in G}
            def rooted(v,par):
                return str(c[v])+"("+''.join(sorted(rooted(w,v) for w in G[v] if w!=par))+")"
            key = min(rooted(v,None) for v in G)
            A = [v for v in G if not c[v]]
            B = [v for v in G if c[v]]
            edges = tuple((i,j) for i,v in enumerate(B) for j,w in enumerate(A) if G.has_edge(v,w))
            types[key] = (key,len(A),len(B),edges)
    return tuple(sorted(types.values()))

def forest_masks(a,h):
    if h == n-1:
        configs = [(t,) for t in component_types(n)]
    else:
        assert h == n-2
        configs = [(u,v) for k in range(1,n//2+1)
                   for u in component_types(k) for v in component_types(n-k)
                   if 2*k!=n or u[0]<=v[0]]
    out = []
    for ts in configs:
        if sum(t[1] for t in ts)!=a:
            continue
        H = s = t = 0
        for key,x,y,E in ts:
            H |= sum(1 << positions(a+t+i,s+j) for i,j in E)
            s += x
            t += y
        assert H.bit_count()==h
        out.append(H)
    assert len(out)==len(set(out))
    return sorted(out)

@lru_cache(None)
def catalogs(a,q):
    b = n-a
    A = (1<<a)-1
    B = F^A
    BA = rectangle(B,A)
    ans = []
    for i,j in combinations(range(n),2):
        alive = F^(1<<i)^(1<<j)
        X = alive
        while X:
            Y = alive^X
            xa,xb,ya,yb = X&A,X&B,Y&A,Y&B
            if (xb and ya and min(X.bit_count(),Y.bit_count())>=2 and
                xa.bit_count()*max(0,4-a+ya.bit_count())<=q and
                yb.bit_count()*max(0,4-b+xb.bit_count())<=q):
                neg = rectangle(X,Y)
                # Mandatory heavy indegrees on YA and outdegrees on XB
                # after all the light entries of this rectangle are zeroed.
                ans.append((neg&BA,neg&~BA,ya,max(0,5-a+xa.bit_count()),
                            xb,max(0,5-b+yb.bit_count())))
            X = (X-1)&alive
    return ans

def failures(R):
    U = [0]*(1<<n)
    for X in range(1,1<<n):
        u = X & -X
        U[X] = U[X^u] | R[u.bit_length()-1]
        if X.bit_count()<=n-3 and U[X].bit_count()<X.bit_count()+3:
            yield X,F^U[X]

def audit(D):
    R = [r|(1<<i) for i,r in enumerate(D)]
    assert next(failures(R),None) is None
    for i in range(n):
        R[i] ^= 1<<i
        if next(failures(R),None) is not None:
            R[i] |= 1<<i
    assert next(failures(R),None) is None
    for i,r in enumerate(R):
        for j in bits(r):
            R[i] ^= 1<<j
            assert next(failures(R),None) is not None
            R[i] |= 1<<j
    assert [r & ~(1<<i) for i,r in enumerate(R)]==D
    T = [sum(1<<i for i in range(n) if D[i]&(1<<j)) for j in range(n)]
    deg = [(T[i].bit_count(),D[i].bit_count()) for i in range(n)]
    assert (3,3) not in deg
    def reach(M,x,live):
        U = 1<<x
        while True:
            V = U
            for i in bits(U):
                V |= M[i]&live
            if V==U:
                return U
            U = V
    dels = [sum(1<<i for i in t) for k in range(3) for t in combinations(range(n),k)]
    for S in dels:
        L = F^S
        x = next(bits(L))
        assert reach(D,x,L)==reach(T,x,L)==L
    E = [(x,y) for x,r in enumerate(D) for y in bits(r)]
    cuts = []
    for x,y in E:
        D[x] ^= 1<<y
        for S in dels:
            if S&((1<<x)|(1<<y)):
                continue
            X = reach(D,x,F^S)
            if not X&(1<<y):
                break
        else:
            raise AssertionError(("noncritical",x,y))
        D[x] |= 1<<y
        Y = F^(X|S)
        assert [(i,j) for i in bits(X) for j in bits(D[i]&Y)]==[(x,y)]
        cuts.append((x,y,S,X))
    print("COUNTEREXAMPLE base row masks",R,"p identity; arcs",E,"(in,out)",deg,
          "deletion sets",len(dels),"cuts (tail,head,S mask,X mask)",cuts,flush=True)

def decide(a,q,h,H,deadline):
    b = n-a
    A = (1<<a)-1
    B = F^A
    heavy = list(bits(H))
    d = [0]*n
    for e in heavy:
        u,v = divmod(e,n)
        d[u] += 1
        d[v] += 1
    lev = [sum(1<<i for i in range(n) if d[i]>=t) for t in range(n+1)]
    W = {e:set() for e in heavy}
    for BA,neg,ya,ra,xb,rb in catalogs(a,q):
        hit = H&BA
        if hit and not hit&(hit-1) and not (ya&~lev[ra] or xb&~lev[rb]):
            W[hit.bit_length()-1].add(neg)
    if not all(W.values()):
        return "missing heavy rectangle"
    light = (rectangle(F,F) ^ rectangle(B,A)) & ~sum(1<<positions(i,i) for i in range(n))
    ids = lambda m: [e+1 for e in bits(m)]
    P = IDPool(start_from=n*n+1)
    with Solver(name='g4') as s:
        def card(m,lo,hi):
            vs = ids(m)
            if lo>hi or hi<0 or lo>len(vs):
                s.add_clause([])
                return
            if lo>0:
                s.append_formula(CardEnc.atleast(vs,lo,vpool=P,encoding=EncType.seqcounter).clauses)
            if hi<len(vs):
                s.append_formula(CardEnc.atmost(vs,hi,vpool=P,encoding=EncType.seqcounter).clauses)
        m = 3*n+h-q
        for i in range(n):
            row = rectangle(1<<i,F)&light
            col = rectangle(F,1<<i)&light
            if i<a:
                card(row,3,3)
                card(col,4-d[i],4+(m-3*b-4*a)-d[i])
            else:
                card(col,3,3)
                card(row,4-d[i],4+(m-3*a-4*b)-d[i])
        card(rectangle(A,B),q,q)
        for i,j in combinations(range(n),2):
            alive = F^(1<<i)^(1<<j)
            s.add_clause(ids(rectangle(A&alive,B&alive)))
        for e,ws in W.items():
            # A larger forbidden rectangle of light entries is redundant
            # when a smaller forbidden set already witnesses the same edge.
            small = []
            for z in sorted(ws,key=lambda z:(z.bit_count(),z)):
                if not any(w&z==w for w in small):
                    small.append(z)
            common = small[0]
            for z in small[1:]:
                common &= z
            for v in ids(common):
                s.add_clause([-v])
            if common in small:
                continue
            opts = []
            for z in small:
                g = P.id()
                opts.append(g)
                for v in ids(z^common):
                    s.add_clause([-g,-v])
            s.add_clause(opts)
        while True:
            left = deadline-monotonic()
            if left<=0:
                return "UNKNOWN"
            timer = Timer(left,s.interrupt)
            timer.daemon = True
            timer.start()
            try:
                s.conf_budget(180000)
                result = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                s.clear_interrupt()
            if result is None:
                return "UNKNOWN"
            if result is False:
                return "UNSAT"
            model = set(s.get_model())
            eword = H | sum(1<<v for v in bits(light) if v+1 in model)
            D = [(eword>>(n*i))&F for i in range(n)]
            f = list(failures([r|(1<<i) for i,r in enumerate(D)]))
            if not f:
                audit(D)
                return "COUNTEREXAMPLE"
            for X,Y in f:
                box = rectangle(X,Y)
                assert not box&H
                s.add_clause(ids(box&light))

# The logged order-ten bounds force A (outdegree 3) and B (indegree 3)
# to partition the vertices. Up to reversal these are all (a,q,h).
# h=9 forces a colored spanning tree; h=8 forces a two-component forest,
# including the possible isolated vertex.
end = monotonic()+225
for a,q,h in [(4,3,9),(5,3,8),(5,3,9),(5,4,9)]:
    hs = forest_masks(a,h)
    hist = Counter()
    unknown = []
    for H in hs:
        if monotonic()>=end:
            break
        outcome = decide(a,q,h,H,min(end,monotonic()+2.5))
        hist[outcome] += 1
        if outcome=="UNKNOWN":
            unknown.append(hex(H))
        if outcome=="COUNTEREXAMPLE":
            raise SystemExit
    print("(a,b,q,h)",(a,n-a,q,h),"colored forest types",len(hs),
          "outcomes",dict(hist),"unvisited",len(hs)-sum(hist.values()),
          "unknown heavy masks",unknown,flush=True)
```
