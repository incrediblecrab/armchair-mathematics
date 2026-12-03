```python
from itertools import combinations
from time import monotonic
from collections import Counter
import networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc
from pysat.formula import IDPool

V = range(14)
H = range(7)
F = (1 << 14) - 1
t = lambda i: (i+7)%14
trees = [sorted(tuple(sorted(e)) for e in T.edges()) for T in nx.nonisomorphic_trees(7)]
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
Slist = [sum(1<<i for i in s) for k in range(3) for s in combinations(V,k)]
assert len(Slist)==106

def reach(a,i,live):
    seen = todo = 1<<i
    while todo:
        b = todo & -todo
        todo ^= b
        z = a[b.bit_length()-1] & live & ~seen
        todo |= z
        seen |= z
    return seen

def cuts(a):
    rev = [sum(1<<i for i in V if a[i]>>j&1) for j in V]
    bad = set()
    for s in Slist:
        live = F^s
        i = next(bits(live))
        l = reach(a,i,live)
        r = reach(rev,i,live)
        if l!=live: bad.add((l,live^l))
        if r!=live: bad.add((live^r,r))
    return bad

def blocker(a,i,j):
    b = a[:]
    b[i] ^= 1<<j
    for s in Slist:
        if s & ((1<<i)|(1<<j)): continue
        l = reach(b,i,F^s)
        if not (l>>j&1):
            r = F^(s|l)
            assert [(u,v) for u in bits(l) for v in bits(a[u]&r)]==[(i,j)]
            return s,l
    return None

class Instance:
    def __init__(self,tree,d,pack=True):
        self.edges = tree + ([] if d is None else [(d,d)])
        fixed = {e for i,j in self.edges for e in ((i,j),(j,i))}
        p = IDPool()
        var = p.id
        one = self.one = var()
        cnf = [[one]]
        def add(*xs):
            z = set(xs)
            if one in z or any(-v in z for v in z): return
            cnf.append(sorted(z-{-one}))
        def bound(xs,k,lower=False):
            if (lower and k<=0) or (not lower and k>=len(xs)): return
            if (lower and k>len(xs)) or (not lower and k<0):
                add(); return
            fn = CardEnc.atleast if lower else CardEnc.atmost
            cnf.extend(fn(lits=xs,bound=k,vpool=p).clauses)
        # G is the symmetric split adjacency matrix INCLUDING the matching.
        G = [[-one]*14 for _ in V]
        for i,j in fixed: G[i][j]=one
        for i in H:
            for j in H:
                G[i][t(j)]=G[t(j)][i]=one if i==j else var()
                if i<=j: G[t(i)][t(j)]=G[t(j)][t(i)]=var()
        for i in V:
            free = [x for x in G[i] if abs(x)!=one]
            need = (5 if i<7 else 4)-G[i].count(one)
            bound(free,need,True)
            if i>=7: bound(free,need)
        self.arc = [[G[i][t(j)] if i!=j else -one for j in V] for i in V]
        en = self.en = []
        sides = {i:[] for i in H}
        # A blocker is a private rectangle P x Q of G with |P|+|Q|>=12.
        # Every matching entry is forbidden in it, hence these are disjoint
        # digraph sides P,t(Q) and at most two vertices lie outside.
        for i,j in self.edges:
            g = var()
            en.append(g)
            P,Q = [var() for _ in V],[var() for _ in V]
            add(P[i]); add(Q[j])
            sides[i].append((j,Q))
            sides[j].append((i,P))
            sep = [var() for _ in V]
            bound(sep,2)
            for v in V:
                add(-g,P[v],Q[t(v)],sep[v])
            for u in V:
                for v in V:
                    if (u,v)!=(i,j) and G[u][v]!=-one:
                        add(-P[u],-Q[v],-G[u][v])
            # Both P and Q have >=2 elements when enabled: each endpoint
            # has split degree >=5, so a singleton cannot certify this arc.
            add(-g,*[P[u] for u in V if u!=i])
            add(-g,*[Q[u] for u in V if u!=j])
            if i==j:
                # Swap P and Q if necessary. |P|+|Q|>=12.
                for c in CardEnc.atleast(Q,bound=6,vpool=p).clauses:
                    add(-g,*c)
            # In an intact graph |N(P\{i})|>=|P|-1+3. This saturates
            # the complement of Q, and likewise with P and Q exchanged.
            for X,Y,a,b in ((P,Q,i,j),(Q,P,j,i)):
                for v in V:
                    terms = []
                    for u in V:
                        if u==a or G[u][v]==-one: continue
                        if G[u][v]==one:
                            terms.append(X[u])
                        else:
                            w = var()
                            add(-w,X[u]); add(-w,G[u][v])
                            terms.append(w)
                    add(-g,Y[v],*terms)
        if pack:
            # At row i, two private column sets for different entries
            # are disjoint by neighborhood submodularity after removing i.
            # Inactive cuts can always be set to singleton endpoint sets.
            for i in H:
                for (j,Q),(k,R) in combinations(sides[i],2):
                    if j!=k:
                        for v in V: add(-Q[v],-R[v])
        # Permanent constraints from the intact two-bank cut.
        for s in Slist:
            if s.bit_count()!=2: continue
            x,y = 127&~s,(127<<7)&~s
            for l,r in ((x,y),(y,x)):
                add(*(self.arc[u][v] for u in bits(l) for v in bits(r)))
        self.threshold = [var() for _ in range(len(en)+1)]
        for q in range(1,len(en)+1):
            for c in CardEnc.atleast(en,bound=q,vpool=p).clauses:
                add(-self.threshold[q],*c)
        self.s = Cadical153(bootstrap_with=cnf)

    def query(self,q,sec):
        end = monotonic()+sec
        while monotonic()<end:
            self.s.conf_budget(1800)
            res = self.s.solve_limited(assumptions=[self.threshold[q]])
            if res is None: continue
            if not res: return "U", None
            m = set(self.s.get_model())
            a = [sum(1<<j for j,x in enumerate(row) if x in m) for row in self.arc]
            bad = cuts(a)
            if bad:
                for l,r in bad:
                    c = {self.arc[u][v] for u in bits(l) for v in bits(r)}
                    assert self.one not in c
                    self.s.add_clause(sorted(c-{-self.one}))
                continue
            assert all((a[i]>>j&1)==(a[t(j)]>>t(i)&1) for i in V for j in V)
            assert all(a[i].bit_count()>=4 and a[t(i)].bit_count()==3 for i in H)
            good = []
            for i,j in self.edges:
                w = blocker(a,i,t(j))
                assert (w is None)==(blocker(a,j,t(i)) is None)
                if w is not None: good.append((i,j))
            assert len(good)>=q
            if len(good)==len(self.edges):
                cert = {(i,j):blocker(a,i,j) for i in V for j in bits(a[i])}
                assert all(w is not None for w in cert.values())
                print("HIT masks",a,"(in,out)",[(a[t(i)].bit_count(),a[i].bit_count()) for i in V],
                      "106 intact S masks",Slist,"all (S,L) blockers",cert,flush=True)
            return "S",(a,good)
        return "?",None

start = monotonic()
best = [-1,-1]
for idx in (10,9,6,0,7,4,8,2,5,1,3):
    for flag in (0,1):
        tree = trees[idx]
        center = max(H,key=lambda i:sum(i in e for e in tree))
        d = center if flag else None
        obj = Instance(tree,d)
        upper,lower = len(obj.edges),-1
        log = []
        for q,budget in [(4,2.2),(3,2.8),(2,1.1),(5,1.9),(6,1.0),(1,.6),(0,.5)]:
            if lower>=q or upper<q: continue
            st,model = obj.query(q,budget)
            log.append((q,st))
            if st=="U": upper=q-1
            if model:
                a,good = model
                lower = len(good)
                if lower>best[flag]:
                    best[flag]=lower
                    print("record tree",idx,"diag",d,"masks",a,"critical orbits",good,flush=True)
        print("tree",idx,"diag",d,"bounds",lower,upper,"queries",log,flush=True)
        obj.s.delete()
    if monotonic()-start>260: break
```
