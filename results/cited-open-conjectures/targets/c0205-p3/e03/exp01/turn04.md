```python
from itertools import combinations
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc

V, H, F = range(14), range(7), 16383
def t(i): return (i+7)%14
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

deletions = [sum(1<<i for i in s) for k in range(3) for s in combinations(V,k)]
assert len(deletions)==106

def reach(rows,v,live):
    seen = todo = 1<<v
    while todo:
        b = todo & -todo
        todo ^= b
        z = rows[b.bit_length()-1] & live & ~seen
        todo |= z
        seen |= z
    return seen

def transpose(a):
    return [sum(1<<i for i in V if a[i]>>j&1) for j in V]

def check(a):
    b = transpose(a)
    cuts, counts = set(), []
    for s in deletions:
        live = F^s
        v = next(bits(live))
        l,r = reach(a,v,live),reach(b,v,live)
        counts.append((s,l.bit_count(),r.bit_count()))
        if l!=live: cuts.add((l,live^l))
        if r!=live: cuts.add((live^r,r))
    return cuts,counts

def witness(a,i,j):
    b = a[:]
    b[i] ^= 1<<j
    for s in deletions:
        if s & ((1<<i)|(1<<j)): continue
        l = reach(b,i,F^s)
        if not (l>>j&1):
            r = F^(s|l)
            assert [(u,v) for u in bits(l) for v in bits(a[u]&r)]==[(i,j)]
            return s,l
    return None

class Scope:
    def __init__(self, tree, d):
        self.edges = tree + ([] if d<0 else [(d,d)])
        fixed = {e for i,j in self.edges for e in ((i,j),(j,i))}
        p = IDPool()
        var = p.id
        one = self.one = var()
        cnf = [[one]]
        def add(*xs):
            z = set(xs)
            if one not in z and not any(-v in z for v in z):
                cnf.append(sorted(z-{-one}))
        def bound(xs,k,lower=False,g=None):
            if (lower and k<=0) or (not lower and k>=len(xs)): return
            if (lower and k>len(xs)) or (not lower and k<0):
                add(*([] if g is None else [-g])); return
            fn = CardEnc.atleast if lower else CardEnc.atmost
            cs = fn(lits=xs,bound=k,vpool=p).clauses
            cnf.extend(cs if g is None else [[-g]+c for c in cs])
        G = [[-one]*14 for _ in V]
        for i,j in fixed: G[i][j]=one
        for i in H:
            for j in H:
                G[i][t(j)]=G[t(j)][i]=one if i==j else var()
                if i<=j: G[t(i)][t(j)]=G[t(j)][t(i)]=var()
        self.arc = [[G[i][t(j)] if i!=j else -one for j in V] for i in V]
        for i,row in enumerate(G):
            free = [x for x in row if abs(x)!=one]
            need = (5 if i<7 else 4)-row.count(one)
            bound(free,need,True)
            if i>=7: bound(free,need)

        # The union of two distinct degree-four split rows must have size >=5.
        for i,j in combinations(range(7,14),2):
            common = []
            for u in V:
                a,b = G[i][u],G[j][u]
                if -one in (a,b): continue
                if a==one: common.append(b)
                elif b==one or a==b: common.append(a)
                else:
                    w = var(); add(-a,-b,w); common.append(w)
            bound(common,3)

        sides = [[] for _ in H]
        gates = []
        for i,j in self.edges:
            g = var(); gates.append(g)
            P,Q = [var() for _ in V],[var() for _ in V]
            add(P[i]); add(Q[j])
            sides[i].append((j,Q)); sides[j].append((i,P))
            s = [var() for _ in V]
            bound(s,2)
            for u in V: add(-g,P[u],Q[t(u)],s[u])
            for u in V:
                for v in V:
                    if (u,v)!=(i,j) and G[u][v]!=-one:
                        add(-P[u],-Q[v],-G[u][v])
            if i==j: bound(Q,6,True,g)
            for X,Y,x in ((P,Q,i),(Q,P,j)):
                add(-g,*[X[u] for u in V if u!=x])
                # N(X minus its exceptional endpoint) equals the complement of Y:
                # it is contained there, and expansion gives >= |X|-1+3.
                for v in V:
                    hits = []
                    for u in V:
                        if u==x or G[u][v]==-one: continue
                        if G[u][v]==one:
                            hits.append(X[u])
                        else:
                            h = var()
                            add(-h,X[u]); add(-h,G[u][v])
                            hits.append(h)
                    add(-g,Y[v],*hits)
        for group in sides:
            for (j,Q),(k,R) in combinations(group,2):
                if j!=k:
                    for u in V: add(-Q[u],-R[u])
        for s in deletions:
            if s.bit_count()==2:
                x,y = 127&~s,(127<<7)&~s
                for l,r in ((x,y),(y,x)):
                    add(*(self.arc[u][v] for u in bits(l) for v in bits(r)))
        self.targets = [var() for _ in range(len(gates)+1)]
        for q,z in enumerate(self.targets):
            bound(gates,q,True,z)
        self.s = Cadical153(bootstrap_with=cnf)

    def query(self,q,deadline):
        while monotonic()<deadline:
            self.s.conf_budget(1000)
            st = self.s.solve_limited(assumptions=[self.targets[q]])
            if st is None: continue
            if not st: return 'U',None
            m = set(self.s.get_model())
            a = [sum(1<<j for j,z in enumerate(row) if z in m) for row in self.arc]
            bad,counts = check(a)
            if bad:
                for l,r in bad:
                    c = {self.arc[u][v] for u in bits(l) for v in bits(r)}
                    assert self.one not in c
                    self.s.add_clause(sorted(c-{-self.one}))
                continue
            assert all((a[i]>>j&1)==(a[t(j)]>>t(i)&1) for i in V for j in V)
            assert all(a[i].bit_count()>=4 and a[t(i)].bit_count()==3 for i in H)
            good = [(i,j) for i,j in self.edges if witness(a,i,t(j)) is not None]
            assert len(good)>=q
            if len(good)==len(self.edges):
                cert = {(i,j):witness(a,i,j) for i in V for j in bits(a[i])}
                assert all(w is not None for w in cert.values())
                print("HIT",a,"(in,out)",[(a[t(i)].bit_count(),a[i].bit_count()) for i in V],
                      "106 intact checks",counts,"all blockers (S,L)",cert,flush=True)
            return 'S',(a,good)
        return '?',None

start = monotonic()
trees = list(nx.nonisomorphic_trees(7))
scopes = []
for idx,T in enumerate(trees):
    aut = list(nx.isomorphism.GraphMatcher(T,T).isomorphisms_iter())
    roots = sorted({min(a[i] for a in aut) for i in H})
    for d in [-1]+roots:
        scopes.append((idx,d,sorted(tuple(sorted(e)) for e in T.edges())))
assert len(scopes)==59
records, bounds, unresolved = {-1:-1,1:-1}, {}, []
stop = start+279
for ix,(idx,d,tree) in enumerate(scopes):
    # Fair-share the first pass; unspent time is available to later scopes.
    end = min(stop,monotonic()+min(6.7,max(.05,(stop-monotonic())/(59-ix))))
    o = Scope(tree,d)
    lo,hi = -1,len(o.edges)-1  # Full-orbit exclusion from turn 1.
    log = []
    def test(q,sec):
        global lo,hi
        if not lo<q<=hi or monotonic()>=end: return
        st,model = o.query(q,min(end,monotonic()+sec))
        log.append((q,st))
        if st=='U': hi=q-1
        if model:
            a,good = model
            lo=len(good)
            flag = -1 if d<0 else 1
            if lo>records[flag]:
                records[flag]=lo
                print("intact record tree,diag,score:",idx,d,lo,"masks",a,"orbits",good,flush=True)
    test(4,2.4)
    if lo>=4 or hi>3: test(5,.6)
    test(3,1.45)
    test(2,.8)
    test(1,.5)
    test(0,.35)
    o.s.delete()
    bounds[idx,d]=(lo,hi)
    if lo!=hi: unresolved.append((idx,d,lo,hi))
    print("tree",idx,"diag",d,"bounds",lo,hi,log,flush=True)
print("bound histogram",Counter(bounds.values()),"unresolved",unresolved,flush=True)
```
