```python
from itertools import combinations as C, chain
from collections import Counter
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()

def neg(x):
    return not x if type(x) is bool else -x

class CNF:
    def __init__(self):
        self.F = []
        self.n = 0
    def var(self):
        self.n += 1
        return self.n
    def add(self,*xs):
        if not any(x is True for x in xs):
            self.F.append([x for x in xs if x is not False])
    def AND(self,xs):
        xs=list(xs)
        if any(x is False for x in xs):
            return False
        xs=[x for x in xs if x is not True]
        if len(xs)<2:
            return xs[0] if xs else True
        z=self.var()
        self.add(z,*(neg(x) for x in xs))
        for x in xs:
            self.add(-z,x)
        return z
    def OR(self,xs):
        return neg(self.AND(neg(x) for x in xs))
    def cap(self,xs,k):
        xs=list(xs)
        k-=sum(x is True for x in xs)
        xs=[x for x in xs if type(x) is not bool]
        if k<0:
            self.add()
        elif k<len(xs):
            f=CardEnc.atmost(xs,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,f.nv)
            self.F.extend(f.clauses)
    def exact(self,xs,k):
        xs=list(xs)
        self.cap(xs,k)
        self.cap([neg(x) for x in xs],len(xs)-k)

def test(F,seconds,checkseconds):
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        timer=Timer(max(.01,seconds),s.interrupt)
        timer.daemon=True
        timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        if ans is True:
            pos={v for v in s.get_model() if v>0}
            assert all(any(v in pos if v>0 else -v not in pos for v in c) for c in F)
            return 'sat',pos
        if ans is None:
            return '?',None
        proof=s.get_proof()
    k=0
    end=monotonic()+checkseconds
    with Solver(name='m22',bootstrap_with=F) as s:
        for line in chain(proof,['0']):
            if line.startswith('d'):
                continue
            if k%128==0 and monotonic()>end:
                return 'unchecked',None
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if s.propagate(assumptions=[-v for v in c])[0]:
                return 'unchecked',None
            k+=1
            if not c:
                return 'excluded',k
            s.add_clause(c)

# p=8, D=11. A special ordinary column y misses both ends of a red
# prefix edge. Its eleven exceptions plus y are all common red neighbours
# of that edge, so D+y MUST be one of the five orderable twelve-graphs
# from turn 17. Distinct special columns cannot miss the same red pair.
# Construct every possible D with >=1 special and its entire labelled
# list of extension masks, accounting for ALL isomorphisms after deletion.
roots = [0x28085cb970f07801f,0x28085d717170b801f,0x30060f3a71e0f001f,
         0x3006353a71e0f001f,0x30064f39e1e0f001f]
def mask(g):
    return sum(1<<j for j,ab in enumerate(C(range(len(g)),2)) if g.has_edge(*ab))

Ds=[]
ext=[]
for u in roots:
    G=nx.Graph()
    G.add_nodes_from(range(12))
    G.add_edges_from(ab for j,ab in enumerate(C(range(12),2)) if u>>j&1)
    for y in G:
        vs=tuple(a for a in G if a!=y)
        D=nx.relabel_nodes(G.subgraph(vs).copy(),dict(zip(vs,range(11))))
        for i,other in enumerate(Ds):
            if nx.is_isomorphic(D,other):
                break
        else:
            i=len(Ds)
            Ds.append(D)
            ext.append(set())
        for z in nx.algorithms.isomorphism.GraphMatcher(D,Ds[i]).isomorphisms_iter():
            ext[i].add(sum(1<<z[j] for j,a in enumerate(vs) if G.has_edge(a,y)))
print("Eleven-exception graphs admitting a special column:",len(Ds),
      "histogram (D red edges, number of labelled red extensions):",
      dict(Counter((g.number_of_edges(),len(b)) for g,b in zip(Ds,ext))),flush=True)

P=tuple(range(8))
Y=tuple(range(8,14))
D=tuple(range(14,25))
def prefix(h,E,special):
    for a,b,c in C(P,3):
        h.add(E[a,b],E[a,c],E[b,c])
    for a in P:
        h.cap([neg(E[min(a,b),max(a,b)]) for b in P+Y if b!=a],7)
    for y in Y:
        h.add(*(E[a,y] for a in P))
    for T in C(Y,4):
        h.add(*(E[ab] for ab in C(T,2)))
    for T in C(Y,5):
        h.add(*(neg(E[ab]) for ab in C(T,2)))
    for T in C(P+Y,5):
        h.add(*(E[ab] for ab in C(T,2)))
    for a,b,c,d,e,f in C(P+Y,6):
        h.add(*(neg(E[ab]) for ab in ((a,f),(b,f),(b,e),(c,e),(c,d))))
    misses={y:[] for y in Y}
    for a,b in C(P,2):
        ws=[]
        for y in Y:
            w=h.AND((neg(E[a,b]),neg(E[a,y]),neg(E[b,y])))
            ws.append(w)
            misses[y].append(w)
        h.cap(ws,1)
    for y in Y:
        z=h.OR(misses[y])
        h.add(neg(z),special[y])
        h.add(z,neg(special[y]))

# Certified lower bounds on prefix blue cost separate from the cut.
# P has min total blue degree 6. A nonspecial column misses a blue
# clique in P (size <=5) and therefore has >=3 blue prefix neighbours.
# Only RUP-checked budget exclusions improve the analytic bound.
lower={}
for ns in range(7):
    h=CNF()
    E={ab:h.var() for ab in C(P+Y,2)}
    S={y:h.var() for y in Y}
    h.exact(S.values(),ns)
    prefix(h,E,S)
    cost=[z for ab,z in E.items() if ab[0] in P]
    lo=(48+18-2*ns+1)//2
    hi=60
    verified=0
    for attempt in range(8):
        if lo>=hi or monotonic()-start>72:
            break
        mid=min(lo+1,(lo+hi)//2) if attempt<3 else (lo+hi)//2
        f=CNF()
        f.F=h.F.copy()
        f.n=h.n
        f.cap(cost,mid)
        status,v=test(f.F,1.4,2.2)
        if status=='excluded':
            lo=mid+1
            verified+=v
        elif status=='sat':
            hi=min(hi,sum(z in v for z in cost))
        elif mid!=lo:
            f=CNF()
            f.F=h.F.copy()
            f.n=h.n
            f.cap(cost,lo)
            status,v=test(f.F,.9,1.8)
            if status=='excluded':
                lo+=1
                verified+=v
            else:
                break
        else:
            break
    lower[ns]=lo
    print("special columns",ns,"prefix-only cost >=",lo,
          "feasible upper",hi if hi<60 else None,"RUP additions",verified,flush=True)

def cut(i,ns,coupled):
    g=Ds[i]
    h=CNF()
    E={ab:h.var() for ab in C(Y+D,2) if ab[0] in Y}
    for a,b in C(D,2):
        E[a,b]=not g.has_edge(a-14,b-14)
    S={y:(h.var() if coupled else j<ns) for j,y in enumerate(Y)}
    h.exact(S.values(),ns)
    ed=55-g.number_of_edges()
    blueY=[E[ab] for ab in C(Y,2)]
    cross=[E[y,d] for y in Y for d in D]
    h.cap(blueY+cross,min(56,90-lower[ns])-ed)
    for y in Y:
        allowed=[]
        for m in ext[i]:
            z=h.var()
            allowed.append(z)
            for j,d in enumerate(D):
                h.add(-z,neg(E[y,d]) if m>>j&1 else E[y,d])
        h.add(neg(S[y]),*allowed)
        # Each ordinary has degree >=5 in the 18-vertex contraction,
        # including its blue edge to the contracted first vertex.
        h.cap([neg(E[min(y,a),max(y,a)]) for a in D+Y if a!=y],12)
    for d in D:
        h.cap([neg(E[y,d]) for y in Y],11-g.degree(d-14))
    for T in C(Y+D,4):
        h.add(*(E[ab] for ab in C(T,2)))
    for T in C(Y,5):
        h.add(*(neg(E[ab]) for ab in C(T,2)))
    if not coupled:
        # Y is unordered here. Lex-sort its D columns within each class.
        for a,b in zip(Y,Y[1:]):
            if S[a]!=S[b]:
                continue
            eq=True
            for d in D:
                x,z=E[a,d],E[b,d]
                h.add(neg(eq),-x,z)
                w=h.var()
                h.add(neg(eq),x,z,w)
                h.add(neg(eq),-x,-z,w)
                eq=w
        return h
    for a,b in C(P+Y,2):
        if a in P:
            E[a,b]=h.var()
    prefix(h,E,S)
    cp=[z for ab,z in E.items() if ab[0] in P]
    h.cap(cp+blueY+cross,90-ed)
    for y in Y:
        h.cap([neg(E[min(y,a),max(y,a)]) for a in P+Y+D if a!=y],18)
    # P--D is all red. A red suffix triangle plus two common red
    # prefix neighbours is the only remaining way to get a red K5.
    for T in C(Y+D,3):
        if not any(t in Y for t in T):
            continue
        guard=[E[ab] for ab in C(T,2)]
        if any(x is True for x in guard):
            continue
        for a,b in C(P,2):
            h.add(*guard,E[a,b],*(E[v,t] for v in (a,b) for t in T if t in Y))
    return h

# Before SAT, enumerate all 2^15 labelled blue graphs on Y. A special
# column has at least min_m(11-|m|) blue D-neighbours. The contraction
# also needs d_D(y)>=4-d_Y(y). Check all choices of special positions
# by symmetry of this enumeration. This screen does not use a solver.
ij=tuple(C(range(6),2))
degree_screen={}
for ns in range(1,7):
    for v in sorted({min(11-m.bit_count() for m in ls) for ls in ext}):
        degree_screen[ns,v]=1000
for my in range(1<<15):
    ye={ab for j,ab in enumerate(ij) if my>>j&1}
    if any(not any(ab in ye for ab in C(t,2)) for t in C(range(6),4)):
        continue
    if any(all(ab in ye for ab in C(t,2)) for t in C(range(6),5)):
        continue
    deg=[sum(i in ab for ab in ye) for i in range(6)]
    for ns,v in degree_screen:
        b=len(ye)+sum(max(0,4-deg[i],v if i<ns else 0) for i in range(6))
        degree_screen[ns,v]=min(degree_screen[ns,v],b)
pending={}
for ns in range(1,7):
    todo=[]
    for i,(g,ls) in enumerate(zip(Ds,ext)):
        ed=55-g.number_of_edges()
        v=min(11-m.bit_count() for m in ls)
        if ed+degree_screen[ns,v]<=min(56,90-lower[ns]):
            todo.append(i)
    pending[ns]=todo
print("D types surviving degree/budget arithmetic, by special count:",
      {ns:len(todo) for ns,todo in pending.items()},flush=True)

for coupled in (False,True):
    for ns in (6,5,4,3,2,1):
        left=[]
        hist=Counter()
        steps=0
        local=min(start+263,monotonic()+(13 if not coupled else 30))
        todo=pending[ns]
        for j,i in enumerate(todo):
            if monotonic()>local:
                left.extend(todo[j:])
                hist['untested']+=len(todo)-j
                break
            h=cut(i,ns,coupled)
            status,v=test(h.F,1.6 if coupled else .55,3 if coupled else 1.8)
            hist[status]+=1
            if status=='excluded':
                steps+=v
            else:
                left.append(i)
        pending[ns]=left
        print("p=8 D=11 specials",ns,"coupled prefix" if coupled else "cut only",
              dict(hist),"RUP additions",steps,"unexcluded red D masks",
              [hex(mask(Ds[i])) for i in left],flush=True)

print("Eleven exceptions: unresolved special counts",
      [0]+[ns for ns in range(1,7) if pending[ns]],
      "(zero-special D was not restricted to the deletion catalogue).",flush=True)
```
