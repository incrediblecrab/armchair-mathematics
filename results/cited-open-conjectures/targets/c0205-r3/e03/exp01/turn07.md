```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic

import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Order 12, paired diagonal filled, no vertex high on both sides.
# Enumerate the colored heavy forest, then decide all its light completions.
n = 12
F = (1 << n)-1
end = monotonic()+232

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def rect(X,Y):
    return sum(Y << (n*i) for i in bits(X))

@lru_cache(None)
def trees(k):
    ts = {}
    for G in ([nx.empty_graph(1)] if k==1 else nx.nonisomorphic_trees(k)):
        color = nx.algorithms.bipartite.color(G)
        for flip in range(2):
            c = {v:color[v]^flip for v in G}
            def root(v,p):
                return str(c[v])+"("+''.join(sorted(root(w,v) for w in G[v] if w!=p))+")"
            key = min(root(v,-1) for v in G)
            A = [v for v in G if not c[v]]
            B = [v for v in G if c[v]]
            E = tuple((i,j) for i,u in enumerate(B) for j,v in enumerate(A) if G.has_edge(u,v))
            ts[key] = (key,len(A),len(B),E)
    return tuple(sorted(ts.values()))

def forests(a,h):
    def configs(left,num,mink,prev):
        if not num:
            if not left:
                yield ()
            return
        for k in range(mink,left//num+1):
            if num==1 and k!=left:
                continue
            for t in trees(k):
                if k==mink and t[0]<prev:
                    continue
                for rest in configs(left-k,num-1,k,t[0]):
                    yield (t,)+rest
    out = []
    for cfg in configs(n,n-h,1,""):
        if sum(t[1] for t in cfg)!=a:
            continue
        edges = []
        offa = offb = 0
        for _,ka,kb,E in cfg:
            edges.extend((offb+i,offa+j) for i,j in E)
            offa += ka
            offb += kb
        ca = sorted(range(a),key=lambda j:sum(y==j for x,y in edges))
        rb = sorted(range(n-a),key=lambda i:sum(x==i for x,y in edges))
        H = sum(1 << ((a+rb.index(i))*n+ca.index(j)) for i,j in edges)
        assert H.bit_count()==h
        out.append(H)
    assert len(out)==len(set(out))
    return sorted(out)

def failures(D):
    U = [0]*(1<<n)
    for X in range(1,1<<n):
        u = X & -X
        U[X] = U[X^u]|D[u.bit_length()-1]|u
        if X.bit_count()<=n-3 and U[X].bit_count()<X.bit_count()+3:
            yield rect(X,F^U[X])

def audit(D):
    T = [sum(1<<i for i in range(n) if D[i]&(1<<j)) for j in range(n)]
    deg = [(t.bit_count(),r.bit_count()) for t,r in zip(T,D)]
    assert (3,3) not in deg
    def reach(M,x,live):
        X = 1<<x
        while True:
            V = X
            for i in bits(X):
                V |= M[i]&live
            if V==X:
                return X
            X = V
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
    def expands(R):
        U = [0]*(1<<n)
        for X in range(1,1<<n):
            u = X & -X
            U[X] = U[X^u]|R[u.bit_length()-1]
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

def experiment(a,q,h,Hs):
    b = n-a
    A = (1<<a)-1
    B = F^A
    AB = rect(A,B)
    BA = rect(B,A)
    LIGHT = rect(F,F)&~(BA|sum(1<<((n+1)*i) for i in range(n)))
    m = 3*n+h-q
    maxIn,maxOut = 4+m-3*b-4*a,4+m-3*a-4*b
    # Compile rectangles as bitsets over the cut indices. Byte buffers
    # avoid repeatedly copying large integers during catalog construction.
    raw = []
    for i,j in combinations(range(n),2):
        alive = F^(1<<i)^(1<<j)
        X = alive
        while X:
            Y = alive^X
            xa,ya,xb,yb = X&A,Y&A,(X&B)>>a,(Y&B)>>a
            if (xb and ya and min(X.bit_count(),Y.bit_count())>=2 and
                xa.bit_count()*max(0,4-a+ya.bit_count())<=q and
                yb.bit_count()*max(0,4-b+xb.bit_count())<=q):
                raw.append((rect(X,Y),xa,ya,yb,xb))
            X = (X-1)&alive
    nb = (len(raw)+7)//8
    cv = [bytearray(nb) for _ in range(n*n)]
    tabs = [{},{}]
    neg = []
    for t,(box,xa,ya,yb,xb) in enumerate(raw):
        k,bit = t//8,1<<(t%8)
        neg.append(box&LIGHT)
        for e in bits(box):
            cv[e][k] |= bit
        for tab,pat in zip(tabs,[(xa,ya),(yb,xb)]):
            if pat not in tab:
                tab[pat] = bytearray(nb)
            tab[pat][k] |= bit
    cross = [int.from_bytes(z,'little') for z in cv]
    tabs = [{k:int.from_bytes(z,'little') for k,z in tab.items()} for tab in tabs]
    del raw,cv

    @lru_cache(None)
    def local(d,side):
        ans = 0
        cap = (maxIn,maxOut)[side]
        k = len(d)
        L = (1<<k)-1
        for (x,y),z in tabs[side].items():
            xc,yc = x.bit_count(),y.bit_count()
            # Sources in x send 3*xc arcs. At most q of them can use
            # the cross block, and at most q-2 can use any single row
            # because that block contains a matching of size three.
            if (min(q,xc*(q-2))+sum(min(cap-d[j],xc-((x>>j)&1))
                                   for j in bits(L^y)) < 3*xc):
                continue
            if any(4-d[j] > k-xc-1 for j in bits(y)):
                continue
            if sum(max(0,4-d[j]) for j in bits(y)) > sum(
                    min(3,yc-((y>>i)&1)) for i in bits(L^x)):
                continue
            ans |= z
        return ans

    def decide(H):
        es = list(bits(H))
        dc = tuple(sum(bool(H&(1<<(i*n+j))) for i in range(a,n)) for j in range(a))
        dr = tuple(((H>>(i*n))&F).bit_count() for i in range(a,n))
        if max(dc)>maxIn or max(dr)>maxOut:
            return "degree"
        live = local(dc,0)&local(dr,1)
        w = []
        for e in es:
            v = live&cross[e]
            for f in es:
                if f!=e:
                    v &= ~cross[f]
            if not v:
                return "no individual rectangle"
            w.append((v,e))
        ids = lambda x:[i+1 for i in bits(x)]
        P = IDPool(start_from=n*n+1)
        with Solver(name='g4') as s:
            def bounds(M,lo,hi):
                vs = ids(M)
                if lo>hi or hi<0 or lo>len(vs):
                    s.add_clause([])
                    return
                if lo>0:
                    s.append_formula(CardEnc.atleast(vs,lo,vpool=P,encoding=EncType.seqcounter).clauses)
                if hi<len(vs):
                    s.append_formula(CardEnc.atmost(vs,hi,vpool=P,encoding=EncType.seqcounter).clauses)
            for i in range(n):
                row,col = rect(1<<i,F)&LIGHT,rect(F,1<<i)&LIGHT
                if i<a:
                    bounds(row,3,3)
                    bounds(col,4-dc[i],maxIn-dc[i])
                else:
                    bounds(col,3,3)
                    bounds(row,4-dr[i-a],maxOut-dr[i-a])
            bounds(AB,q,q)
            for i,j in combinations(range(n),2):
                livev = F^(1<<i)^(1<<j)
                s.add_clause(ids(rect(A&livev,B&livev)))
            gates = {}
            def impose(pair):
                v,e = pair
                if v.bit_count()>95:
                    # An existential sole-crossing certificate, represented
                    # directly instead of listing a long disjunction of cuts.
                    X = [P.id() for _ in range(n)]
                    Y = [P.id() for _ in range(n)]
                    S = [P.id() for _ in range(n)]
                    s.append_formula(CardEnc.atmost(S,2,vpool=P,encoding=EncType.seqcounter).clauses)
                    for i in range(n):
                        s.add_clause([X[i],Y[i],S[i]])
                        s.add_clause([-X[i],-Y[i]])
                    s.add_clause([X[e//n]])
                    s.add_clause([Y[e%n]])
                    for f in es:
                        if e!=f:
                            s.add_clause([-X[f//n],-Y[f%n]])
                    for f in bits(LIGHT):
                        s.add_clause([-X[f//n],-Y[f%n],-(f+1)])
                    return
                small = []
                for z in sorted({neg[i] for i in bits(v)},key=lambda z:(z.bit_count(),z)):
                    if not any(t&z==t for t in small):
                        small.append(z)
                common = small[0]
                for z in small[1:]:
                    common &= z
                for a1 in ids(common):
                    s.add_clause([-a1])
                if common in small:
                    return
                opts = []
                for z in small:
                    t = z^common
                    if t not in gates:
                        g = P.id()
                        gates[t] = g
                        for a1 in ids(t):
                            s.add_clause([-g,-a1])
                    opts.append(gates[t])
                s.add_clause(opts)
            todo = sorted(w,key=lambda u:u[0].bit_count(),reverse=True)
            impose(todo.pop())
            while True:
                s.conf_budget(30000)
                ans = s.solve_limited()
                if ans is None:
                    return "UNKNOWN"
                if not ans:
                    return "UNSAT"
                model = set(s.get_model())
                light = sum(1<<e for e in bits(LIGHT) if e+1 in model)
                survive = live
                for e in bits(light):
                    survive &= ~cross[e]
                bad = [u for u in reversed(todo) if not u[0]&survive][:3]
                if bad:
                    for u in bad:
                        impose(u)
                        todo.remove(u)
                    continue
                M = H|light
                D = [(M>>(n*i))&F for i in range(n)]
                f = list(failures(D))
                if not f:
                    audit(D)
                    return "COUNTEREXAMPLE"
                for box in f:
                    assert not box&H
                    s.add_clause(ids(box&LIGHT))

    hist = Counter()
    unknown = []
    for ix,H in enumerate(Hs):
        if monotonic()>=end:
            break
        ans = decide(H)
        hist[ans] += 1
        if ans=="UNKNOWN":
            unknown.append(ix)
        if ans=="COUNTEREXAMPLE":
            break
    return hist,unknown

for a,q,h in [(4,3,11),(5,3,10),(5,3,11),(5,4,11),
              (6,3,9),(6,3,10),(6,4,10),(6,3,11),(6,4,11),(6,5,11)]:
    if monotonic()>=end:
        break
    hs = forests(a,h)
    hist,unk = experiment(a,q,h,hs)
    print("(a,b,q,h)",(a,n-a,q,h),"forest types",len(hs),"outcomes",dict(hist),
          "unvisited",len(hs)-sum(hist.values()),"unknown indices",unk,flush=True)
    if hist["COUNTEREXAMPLE"]:
        break
```
