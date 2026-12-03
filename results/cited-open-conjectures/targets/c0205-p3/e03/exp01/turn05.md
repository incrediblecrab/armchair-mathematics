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

SS = [sum(1<<v for v in s) for k in range(3) for s in combinations(V,k)]
def reach(a, v, live):
    seen = todo = 1<<v
    while todo:
        b = todo & -todo
        todo ^= b
        z = a[b.bit_length()-1] & live & ~seen
        todo |= z
        seen |= z
    return seen

def inspect(a):
    rev = [sum(1<<u for u in V if a[u]>>v&1) for v in V]
    bad, passed = set(), [0]*3
    for s in SS:
        live = F^s
        v = next(bits(live))
        l, r = reach(a,v,live), reach(rev,v,live)
        if l!=live: bad.add((l,live^l))
        if r!=live: bad.add((live^r,r))
        if l==r==live: passed[s.bit_count()]+=1
    return bad,passed

def evaluate(a, edges, details=False):
    bad, counts = inspect(a)
    assert not bad and counts==[1,14,91]
    assert all((a[i]>>j&1)==(a[t(j)]>>t(i)&1) for i in V for j in V)
    assert all(a[i].bit_count()>=4 and a[t(i)].bit_count()==3 for i in H)
    fixed = {(u,v) for i,j in edges for u,v in ((i,j),(j,i))}
    assert fixed=={(i,j) for i in H for j in H if a[i]>>t(j)&1}
    good, cert, removable = [],{},{}
    for i in V:
        for j in bits(a[i]):
            if not details and (i,(j+7)%14) not in fixed: continue
            b = a[:]; b[i] ^= 1<<j
            for s in SS:
                if s & ((1<<i)|(1<<j)): continue
                l = reach(b,i,F^s)
                if not (l>>j&1):
                    r = F^(s|l)
                    assert [(u,v) for u in bits(l) for v in bits(a[u]&r)]==[(i,j)]
                    cert[i,j]=(s,l)
                    break
            else:
                bad2,counts2=inspect(b)
                assert not bad2 and counts2==counts
                removable[i,j]=counts2
    for i,j in edges:
        assert ((i,t(j)) in cert)==((j,t(i)) in cert)
        if (i,t(j)) in cert: good.append((i,j))
    if details or len(good)==len(edges):
        if not details: return evaluate(a,edges,True)
        print("verified masks",a,"(in,out)",[(a[t(i)].bit_count(),a[i].bit_count()) for i in V],
              "passed by |S|",counts,"critical arcs",len(cert),"removable",removable,
              "critical heavy orbit representatives (S,L)",
              {(i,t(j)):cert[i,t(j)] for i,j in good},flush=True)
        if not removable: print("HIT: all arc blockers (S,L)",cert,"all intact S masks",SS,flush=True)
    return good

Ts = list(nx.nonisomorphic_trees(7))
trees = [sorted(tuple(sorted(e)) for e in T.edges) for T in Ts]
record = [2496,660,1298,609,4230,10312,4137,9248,2576,2308,12296,770,9217,5248]
evaluate(record,trees[0]+[(0,0)],True)

class Search:
    def __init__(self, tree, d):
        self.edges = es = tree+([(d,d)] if d>=0 else [])
        fixed = {e for i,j in es for e in ((i,j),(j,i))}
        p=self.p=IDPool()
        var=p.id
        one=self.one=var()
        cs=[[one]]
        def add(*xs):
            z=set(xs)
            if one not in z and not any(-w in z for w in z):
                cs.append(sorted(z-{-one}))
        def bound(xs,k,lower=False,guard=None):
            if (lower and k<=0) or (not lower and k>=len(xs)): return
            if (lower and k>len(xs)) or (not lower and k<0):
                add(*([] if guard is None else [-guard])); return
            fn=CardEnc.atleast if lower else CardEnc.atmost
            enc=fn(lits=xs,bound=k,vpool=p).clauses
            cs.extend(enc if guard is None else [[-guard]+c for c in enc])
        G=self.G=[[-one]*14 for _ in V]
        for i,j in fixed: G[i][j]=one
        for i in H:
            for j in H:
                G[i][t(j)]=G[t(j)][i]=one if i==j else var()
                if i<=j: G[t(i)][t(j)]=G[t(j)][t(i)]=var()
        self.a=[[G[i][t(j)] if i!=j else -one for j in V] for i in V]
        for i,row in enumerate(G):
            free=[v for v in row if abs(v)!=one]
            k=(5 if i<7 else 4)-row.count(one)
            bound(free,k,True)
            if i>=7: bound(free,k)
        # 21 light-row arcs, of which q go into the heavy-outdegree bank.
        # The heavy rows have (21-q)+|fixed| arcs between them and both banks.
        bound([G[t(i)][t(j)] for i in H for j in H],len(fixed)-7)
        for s in SS:
            if s.bit_count()==2:
                x,y=127&~s,(127<<7)&~s
                for l,r in ((x,y),(y,x)):
                    add(*(self.a[u][v] for u in bits(l) for v in bits(r)))
        self.active={}
        sides=[[] for _ in H]
        for i,j in es:
            g=var(); self.active[i,j]=g
            P,Q=[var() for _ in V],[var() for _ in V]
            add(P[i]); add(Q[j])
            sides[i].append((j,Q)); sides[j].append((i,P))
            for u in V:
                if u!=i: add(-P[u],g)
                if u!=j: add(-Q[u],g)
            s=[var() for _ in V]
            bound(s,2)
            for u in V: add(-g,P[u],Q[t(u)],s[u])
            for u in V:
                for v in V:
                    if (u,v)!=(i,j) and G[u][v]!=-one:
                        add(-P[u],-Q[v],-G[u][v])
            if i==j: bound(Q,6,True,g)
            for X,Y,x in ((P,Q,i),(Q,P,j)):
                add(-g,*[X[u] for u in V if u!=x])
                for v in V:
                    hits=[]
                    for u in V:
                        if u==x or G[u][v]==-one: continue
                        entry=G[u][v]
                        if entry==one: hits.append(X[u])
                        else:
                            w=var()
                            add(-w,entry); add(-w,X[u])
                            hits.append(w)
                    add(-g,Y[v],*hits)
        for group in sides:
            for (j,Q),(k,R) in combinations(group,2):
                if j!=k:
                    for u in V: add(-Q[u],-R[u])
        self.s=Cadical153(bootstrap_with=cs)
        self.xsets=set()
        # Seed expansion for small light-row sets; larger sets are separated lazily.
        for us in combinations(range(7,14),2): self.expand(sum(1<<u for u in us))

    def expand(self,m):
        if m in self.xsets or not 1<=m.bit_count()<=11: return
        self.xsets.add(m)
        one=self.one
        cols=[{self.G[u][v] for u in bits(m)}-{-one} for v in V]
        need=m.bit_count()+3-sum(one in z for z in cols)
        if need<=0: return
        free=[]
        for z in cols:
            if not z or one in z: continue
            if len(z)==1: free.append(next(iter(z)))
            else:
                h=self.p.id()
                self.s.add_clause([-h]+sorted(z))
                free.append(h)
        if need>len(free): self.s.add_clause([])
        else:
            for c in CardEnc.atleast(free,bound=need,vpool=self.p).clauses:
                self.s.add_clause(c)

    def tryset(self,chosen,deadline):
        ax=[v if e in chosen else -v for e,v in self.active.items()]
        while monotonic()<deadline:
            self.s.conf_budget(600)
            st=self.s.solve_limited(assumptions=ax)
            if st is None: continue
            if not st: return 'U',None
            model=set(self.s.get_model())
            a=[sum(1<<j for j,z in enumerate(row) if z in model) for row in self.a]
            bad,_=inspect(a)
            if not bad:
                good=evaluate(a,self.edges)
                assert set(chosen)<=set(good)
                return 'S',(a,good)
            for l,r in sorted(bad):
                z={self.a[u][v] for u in bits(l) for v in bits(r)}
                assert self.one not in z
                self.s.add_clause(sorted(z-{-self.one}))
                self.expand(l)
                self.expand(sum(1<<t(v) for v in bits(r)))
        return '?',None

unresolved=[(0,-1,3),(9,-1,2),(10,1,2),(1,2,3),(1,3,3),(3,0,3),
            (3,6,3),(4,0,3),(4,2,3),(5,0,3),(6,2,3),(6,4,3),(8,2,3)]
stop=monotonic()+274
for pos,(idx,d,q) in enumerate(unresolved):
    deadline=monotonic()+(stop-monotonic())/(len(unresolved)-pos)
    o=Search(trees[idx],d)
    autos=[a for a in nx.isomorphism.GraphMatcher(Ts[idx],Ts[idx]).isomorphisms_iter()
           if d<0 or a[d]==d]
    def image(E,a):
        return tuple(sorted(tuple(sorted((a[i],a[j]))) for i,j in E))
    reps={min(image(E,a) for a in autos) for E in combinations(o.edges,q)}
    queue=sorted(reps,key=lambda E:(-len({u for e in E for u in e}),sum(i==j for i,j in E),E))
    unknown=queue
    solved=0
    hit=None
    for quantum in (.18,.7,2.0,7.0,22.0):
        rest=[]
        for chosen in unknown:
            if monotonic()>=deadline:
                rest.append(chosen); continue
            st,model=o.tryset(chosen,min(deadline,monotonic()+quantum))
            if st=='S':
                hit=model
                break
            if st=='U': solved+=1
            else: rest.append(chosen)
        unknown=rest
        if hit or not unknown or monotonic()>=deadline: break
    if hit:
        print("scope",idx,d,"exact maximum",len(hit[1]),"masks",hit[0],"good",hit[1],flush=True)
    else:
        assert solved+len(unknown)==len(reps)
        print("scope",idx,d,"target",q,"excluded triples/pairs",solved,"of",len(reps),
              "remaining",len(unknown),"exact maximum" if not unknown else "lower bound",q-1,flush=True)
    o.s.delete()
```
