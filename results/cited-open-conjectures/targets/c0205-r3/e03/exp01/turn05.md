```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from threading import Timer
from time import monotonic

import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Exhaust the order-11 paired-base projections for which the outdegree-3
# and indegree-3 classes partition the rows. Filling the paired diagonal
# neither adds digraph arcs nor changes any disjoint sole-crossing cut.
n = 11
F = (1 << n)-1

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

@lru_cache(None)
def rect(X,Y):
    return sum(Y << (n*i) for i in bits(X))

@lru_cache(None)
def components(k):
    ts = {}
    for G in ([nx.empty_graph(1)] if k==1 else nx.nonisomorphic_trees(k)):
        color = nx.algorithms.bipartite.color(G)
        for flip in range(2):
            c = [color[i]^flip for i in range(k)]
            def root(i,par):
                return str(c[i])+'('+''.join(sorted(root(j,i) for j in G[i] if j!=par))+')'
            key = min(root(i,-1) for i in G)
            A = [i for i in G if not c[i]]
            B = [i for i in G if c[i]]
            E = tuple((i,j) for i,x in enumerate(B) for j,y in enumerate(A) if G.has_edge(x,y))
            ts[key] = (key,len(A),len(B),E)
    return tuple(sorted(ts.values()))

def forests(a,h):
    if h==n-1:
        configs = ((t,) for t in components(n))
    else:
        assert h==n-2
        configs = ((u,v) for k in range(1,n//2+1)
                   for u in components(k) for v in components(n-k)
                   if 2*k!=n or u[0]<=v[0])
    hs = []
    for cfg in configs:
        if sum(t[1] for t in cfg)!=a:
            continue
        H = s = t = 0
        for key,x,y,E in cfg:
            H |= sum(1 << ((a+t+i)*n+s+j) for i,j in E)
            s += x
            t += y
        assert H.bit_count()==h
        hs.append(H)
    assert len(set(hs))==len(hs)
    return sorted(hs)

@lru_cache(None)
def catalog(a,q):
    b = n-a
    A = (1<<a)-1
    B = F^A
    BA = rect(B,A)
    groups = defaultdict(list)
    for i,j in combinations(range(n),2):
        alive = F^(1<<i)^(1<<j)
        X = alive
        while X:
            Y = alive^X
            xa,xb,ya,yb = X&A,X&B,Y&A,Y&B
            if (xb and ya and min(X.bit_count(), Y.bit_count()) >= 2
                and xa.bit_count()*max(0,4-a+ya.bit_count())<=q
                and yb.bit_count()*max(0,4-b+xb.bit_count())<=q):
                neg = rect(X,Y)&~BA
                groups[xb,ya].append((neg,max(0,5-a+xa.bit_count()),
                                        max(0,5-b+yb.bit_count())))
            X = (X-1)&alive
    return [(rect(xb,ya),xb,ya,terms) for (xb,ya),terms in groups.items()]

def expansion_failures(R):
    U = [0]*(1<<n)
    for X in range(1,1<<n):
        u = X & -X
        U[X] = U[X^u] | R[u.bit_length()-1]
        if X.bit_count()<=n-3 and U[X].bit_count()<X.bit_count()+3:
            yield X,F^U[X]

def audit(D):
    R = [r|(1<<i) for i,r in enumerate(D)]
    assert next(expansion_failures(R),None) is None
    for i in range(n):
        R[i] ^= 1<<i
        if next(expansion_failures(R),None) is not None:
            R[i] |= 1<<i
    assert next(expansion_failures(R),None) is None
    for i,r in enumerate(R):
        for j in bits(r):
            R[i] ^= 1<<j
            assert next(expansion_failures(R),None) is not None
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
    m = 3*n+h-q
    maxIn = 4+(m-3*b-4*a)
    maxOut = 4+(m-3*a-4*b)
    if max(d[:a])>maxIn or max(d[a:])>maxOut:
        return "degree"
    mind = [n+1]*(1<<n)
    for X in range(1,1<<n):
        u = X & -X
        mind[X] = min(mind[X^u],d[u.bit_length()-1])
    W = {e:set() for e in heavy}
    for BA,xb,ya,terms in catalog(a,q):
        hit = H&BA
        if hit and not hit&(hit-1):
            ws = W[hit.bit_length()-1]
            da,db = mind[ya],mind[xb]
            ws.update(z for z,ra,rb in terms if ra<=da and rb<=db)
    if not all(W.values()):
        return "missing heavy rectangle"
    light = (rect(F,F) ^ rect(B,A)) & ~sum(1<<(n+1)*i for i in range(n))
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
        for i in range(n):
            row = rect(1<<i,F)&light
            col = rect(F,1<<i)&light
            if i<a:
                card(row,3,3)
                card(col,4-d[i],maxIn-d[i])
            else:
                card(col,3,3)
                card(row,4-d[i],maxOut-d[i])
        card(rect(A,B),q,q)
        for i,j in combinations(range(n),2):
            both = F^(1<<i)^(1<<j)
            s.add_clause(ids(rect(A&both,B&both)))
        # Every surviving light assignment must avoid at least one forbidden
        # set per heavy edge. Reuse identical sets of negative literals.
        gates = {}
        for ws in W.values():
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
                rem = z^common
                if rem not in gates:
                    g = P.id()
                    gates[rem] = g
                    for v in ids(rem):
                        s.add_clause([-g,-v])
                opts.append(gates[rem])
            s.add_clause(opts)
        while True:
            left = deadline-monotonic()
            if left<=0:
                return "UNKNOWN"
            timer = Timer(left,s.interrupt)
            timer.daemon = True
            timer.start()
            try:
                s.conf_budget(300000)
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
            f = list(expansion_failures([r|(1<<i) for i,r in enumerate(D)]))
            if not f:
                audit(D)
                return "COUNTEREXAMPLE"
            for X,Y in f:
                box = rect(X,Y)
                assert not box&H
                s.add_clause(ids(box&light))

profiles = []
for a in range(4,n-3):
    for b in range(a,n-a+1):
        for h in range(2*n-a-b):
            for q in range(max(0,3-(n-a-b)),3*min(a,b)+1):
                m = 3*(a+b)+h-q
                if m>=4*n-min(a,b):
                    profiles.append((a,b,q,h))
print("all order-11 profiles up to reversal from counts",profiles,flush=True)
end = monotonic()+235
for a,b,q,h in profiles:
    if a+b!=n:
        continue
    hs = forests(a,h)
    hist = Counter()
    unknown = []
    for H in hs:
        if monotonic()>=end:
            break
        result = decide(a,q,h,H,min(end,monotonic()+1.8))
        hist[result] += 1
        if result=="UNKNOWN":
            unknown.append(hex(H))
        if result=="COUNTEREXAMPLE":
            raise SystemExit
    print((a,b,q,h),"colored forest types",len(hs),"outcomes",dict(hist),
          "unvisited",len(hs)-sum(hist.values()),"unknown",unknown,flush=True)
```
