```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic

import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Last order-11 profile: A=0..4, B=5..9, z=10. The heavy graph
# is a tree between B+z_out and A+z_in. z_out z_in is forbidden.
n, F = 11, 2047
def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def rect(X,Y):
    return sum(Y << (n*i) for i in bits(X))

def trees():
    seen = {}
    for G in nx.nonisomorphic_trees(12):
        if max(dict(G.degree()).values())>4:
            continue
        c = nx.algorithms.bipartite.color(G)
        L = [i for i in G if c[i]]
        R = [i for i in G if not c[i]]
        if len(L)!=6:
            continue
        for x in L:
            for y in R:
                if G.has_edge(x,y):
                    continue
                def rooted(i,par,mark):
                    return ('Z' if i==mark else 'v')+'('+''.join(
                        sorted(rooted(j,i,mark) for j in G[i] if j!=par))+')'
                # The marked pair is unordered up to reversing all arcs.
                key = min(rooted(x,-1,y),rooted(y,-1,x))
                if key in seen:
                    continue
                cols = sorted(set(L)-{x},key=lambda i:(G.degree(i),i))+[x]
                rows = sorted(set(R)-{y},key=lambda i:(G.degree(i),i))+[y]
                H = sum(1<<((5+i)*n+(j if j<5 else 10))
                        for i,u in enumerate(rows) for j,v in enumerate(cols)
                        if G.has_edge(u,v))
                assert H.bit_count()==11 and not (H>>(11*10+10))&1
                seen[key] = H
    return sorted(seen.values())

def audit(D):
    def tr(M):
        return [sum(1<<i for i,r in enumerate(M) if r&(1<<j)) for j in range(n)]
    def reach(M,x,live):
        U = 1<<x
        while True:
            V = U
            for i in bits(U):
                V |= M[i]&live
            if V==U:
                return U
            U = V
    T = tr(D)
    deg = [(t.bit_count(),r.bit_count()) for t,r in zip(T,D)]
    assert (3,3) not in deg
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
        assert [(a,b) for a in bits(X) for b in bits(D[a]&(F^(X|S)))]==[(x,y)]
        cuts.append((x,y,S,X))
    def expands(M):
        U = [0]*(1<<n)
        for X in range(1,1<<n):
            u = X & -X
            U[X] = U[X^u]|M[u.bit_length()-1]
            if X.bit_count()<=n-3 and U[X].bit_count()<X.bit_count()+3:
                return False
        return True
    R = [r|(1<<i) for i,r in enumerate(D)]
    for i in range(n):
        R[i] ^= 1<<i
        if not expands(R):
            R[i] |= 1<<i
    assert expands(R)
    for i,r in enumerate(R):
        for j in bits(r):
            R[i] ^= 1<<j
            assert not expands(R)
            R[i] |= 1<<j
    print("COUNTEREXAMPLE base row masks",R,"p identity; arcs",E,"(in,out)",deg,
          "strong deletion sets",len(dels),"cuts (tail,head,S mask,X mask)",cuts,flush=True)

A, B, Z = 31, 31<<5, 1<<10
HEAVY = rect(B|Z,A|Z)
LIGHT = rect(F,F)&~(HEAVY|sum(1<<(12*i) for i in range(n)))
AB = rect(A,B)
cross = [0]*(n*n)
neg = []
bylocal = [{},{}]
for i,j in combinations(range(n),2):
    live = F^(1<<i)^(1<<j)
    X = live
    while X:
        Y = live^X
        if min(X.bit_count(),Y.bit_count())>=2 and X&(B|Z) and Y&(A|Z):
            xa,ya,xb,yb = X&A,Y&A,(X&B)>>5,(Y&B)>>5
            ac = ya|(32 if Y&Z else 0)
            br = xb|(32 if X&Z else 0)
            # q=2 is a matching. The following are lower bounds on the
            # number of its arcs required by individual light row/col degrees.
            needa = max(0,ac.bit_count()-2)
            needb = max(0,br.bit_count()-2)
            if (xa.bit_count()*needa<=min(2,xa.bit_count(),5-yb.bit_count()) and
                yb.bit_count()*needb<=min(2,yb.bit_count(),5-xa.bit_count())):
                bit = 1<<len(neg)
                box = rect(X,Y)
                neg.append(box&LIGHT)
                for e in bits(box):
                    cross[e] |= bit
                for tab,pat in zip(bylocal,[(xa,ac),(yb,br)]):
                    tab[pat] = tab.get(pat,0)|bit
        X = (X-1)&live

@lru_cache(None)
def local_ok(d,x,y):
    # Five low rows each need 3 distinct columns. The real six
    # columns have demands 4-d[j]; a dummy column of demand 2
    # models the two distinct A->B tails (or heads after reversal).
    # All cells of x times y and the five true loops are unavailable.
    demand = tuple(4-t for t in d)
    for u in range(1,32):
        cap = min(2,u.bit_count())
        for j,v in enumerate(demand):
            rows = u & ~(1<<j)
            if y&(1<<j):
                rows &= ~x
            cap += min(v,rows.bit_count())
        if cap<3*u.bit_count():
            return False
    return True

@lru_cache(None)
def local_mask(d,side):
    m = 0
    for (x,y),z in bylocal[side].items():
        if local_ok(d,x,y):
            m |= z
    return m

def expand_cuts(D):
    U = [0]*(1<<n)
    for X in range(1,1<<n):
        u = X & -X
        U[X] = U[X^u]|D[u.bit_length()-1]|u
        if X.bit_count()<=n-3 and U[X].bit_count()<X.bit_count()+3:
            yield rect(X,F^U[X])

def test(H):
    es = list(bits(H))
    dc = tuple(sum(bool(H&(1<<(i*n+j))) for i in range(5,11)) for j in [0,1,2,3,4,10])
    dr = tuple(((H>>(i*n))&F).bit_count() for i in range(5,11))
    live = local_mask(dc,0)&local_mask(dr,1)
    w = []
    for e in es:
        v = live&cross[e]
        for f in es:
            if e!=f:
                v &= ~cross[f]
        if not v:
            return "no individual rectangle"
        w.append(v)
    ids = lambda x:[i+1 for i in bits(x)]
    P = IDPool(start_from=122)
    with Solver(name='g4') as s:
        def eq(m,k):
            s.append_formula(CardEnc.equals(ids(m),k,vpool=P,encoding=EncType.seqcounter).clauses)
        for i in range(5):
            eq(rect(1<<i,F)&LIGHT,3)
            eq(rect(F,1<<(5+i))&LIGHT,3)
            for m in (rect(1<<i,B),rect(A,1<<(5+i))):
                for a,b in combinations(ids(m),2):
                    s.add_clause([-a,-b])
        for j,k in zip([0,1,2,3,4,10],dc):
            eq(rect(A,1<<j),4-k) if j==10 else eq(rect(A^(1<<j),1<<j),4-k)
        for i,k in zip(range(5,11),dr):
            eq(rect(1<<i,B&~(1<<i)),4-k)
        eq(AB,2)
        gates = {}
        def impose(v):
            small = []
            for z in sorted({neg[i] for i in bits(v)},key=lambda m:(m.bit_count(),m)):
                if not any(t&z==t for t in small):
                    small.append(z)
            common = small[0]
            for z in small[1:]:
                common &= z
            for a in ids(common):
                s.add_clause([-a])
            if common in small:
                return
            opts = []
            for z in small:
                t = z^common
                if t not in gates:
                    g = P.id()
                    gates[t] = g
                    for a in ids(t):
                        s.add_clause([-g,-a])
                opts.append(gates[t])
            s.add_clause(opts)
        todo = sorted(w,key=int.bit_count,reverse=True)
        impose(todo.pop())
        while True:
            s.conf_budget(30000)
            res = s.solve_limited()
            if res is None:
                return "UNKNOWN"
            if res is False:
                return "UNSAT"
            model = set(s.get_model())
            light = sum(1<<e for e in bits(LIGHT) if e+1 in model)
            survive = live
            for e in bits(light):
                survive &= ~cross[e]
            bad = [v for v in reversed(todo) if not v&survive][:2]
            if bad:
                for v in bad:
                    impose(v)
                    todo.remove(v)
                continue
            M = H|light
            D = [(M>>(n*i))&F for i in range(n)]
            f = list(expand_cuts(D))
            if not f:
                audit(D)
                return "COUNTEREXAMPLE"
            for t in f:
                assert not t&H
                s.add_clause(ids(t&LIGHT))

hs = trees()
print("marked colored tree types up to reversal and degree <=4",len(hs),"rectangles",len(neg),flush=True)
start = monotonic()
hist = Counter()
for idx,H in enumerate(hs):
    if monotonic()-start>228:
        break
    ans = test(H)
    hist[ans] += 1
    if ans=="COUNTEREXAMPLE":
        break
    if ans=="UNKNOWN":
        print("UNKNOWN tree",idx,hex(H),flush=True)
print("outcomes",dict(hist),"visited",sum(hist.values()),"unvisited",len(hs)-sum(hist.values()))
```
