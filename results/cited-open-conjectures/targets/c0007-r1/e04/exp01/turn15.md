```python
from itertools import combinations as C, permutations, chain
from collections import Counter
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

begin = monotonic()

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
    def cap(self,xs,k,guard=False):
        xs=list(xs)
        k-=sum(x is True for x in xs)
        xs=[x for x in xs if type(x) is not bool]
        if k<0:
            self.add(guard)
        elif k<len(xs):
            f=CardEnc.atmost(xs,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(f.nv,self.n)
            for c in f.clauses:
                self.add(guard,*c)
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

def limited(s,sec):
    t=Timer(max(.01,sec),s.interrupt)
    t.daemon=True
    t.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def check(F,proof,sec):
    end=monotonic()+sec
    k=0
    with Solver(name='m22',bootstrap_with=F) as s:
        for line in chain(proof,['0']):
            if line.startswith('d'):
                continue
            if k%128==0 and monotonic()>end:
                return None
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if s.propagate(assumptions=[-x for x in c])[0]:
                return None
            k+=1
            if not c:
                return k
            s.add_clause(c)

# p=8. Contract [1,8] to its union-of-blue-neighbours vertex z.
# The resulting 18-vertex K4/AP6 avoider has <=62 blue edges.
# Let D be its red neighbourhood at z (the exceptions), and Y its
# blue neighbourhood (ordinary columns). Turn 14 forces P=[1,8] to
# be red-triangle-free. D too is red-triangle-free, since P has a
# red edge and P--D is entirely red. This red join gives a useful
# test for expanding z back into P: the common red suffix neighbours
# of EVERY red pair of P include all of D and form a K3/AP6 avoider,
# so at most 12-|D| ordinary columns can miss that pair. In particular
# at |D|=12 EVERY ordinary column must cover every red edge in P.
#
# Split by the entire unordered graph on Y, keeping P and D each in
# their physical order. First test just the contracted degree cut,
# then enforce the ordered prefix expansion and original clique clauses.
def make(d,g,stage):
    h=CNF()
    P=tuple(range(8))
    D=tuple(range(8,8+d))
    Y=tuple(range(8+d,25))
    T=D+Y
    V=P+T
    E={}
    for a,b in C(V,2):
        if a in P and b in D:
            v=False
        elif a in Y:
            v=g.has_edge(Y.index(a),Y.index(b))
        else:
            v=h.var()
        E[a,b]=E[b,a]=v  # True = blue
    yedges=g.number_of_edges()
    def redcl(S):
        return not any(E[a,b] is True for a,b in C(S,2))
    if any(redcl(S) for S in C(Y,4)) or any(
            all(E[a,b] for a,b in C(S,2)) for S in C(Y,5)):
        h.add()
        return h,E,None,V
    xd=[E[a,b] for a in D for b in Y]
    xp=[E[a,b] for a in P for b in Y]
    minD={12:37,11:29,10:20}[d]
    budget=62-len(Y)-yedges
    h.cap(xd,budget-minD)
    for y in Y:
        h.cap([neg(E[a,y]) for a in D],d-(4-g.degree(Y.index(y))))
    for a,b in C(Y,2):
        if E[a,b]:
            continue
        inside=sum(redcl((a,b,c)) for c in Y if c not in (a,b))
        h.cap([h.AND((neg(E[i,a]),neg(E[i,b]))) for i in D],5-inside)
    for S in C(Y,3):
        if redcl(S):
            for i in D:
                h.add(*(E[i,y] for y in S))
    if stage==0:
        for a,b in zip(D,D[1:]):
            equal=True
            for y in Y:
                x,z=E[a,y],E[b,y]
                h.add(neg(equal),-x,z)
                nxt=h.var()
                h.add(neg(equal),x,z,nxt)
                h.add(neg(equal),-x,-z,nxt)
                equal=nxt
        return h,E,None,V

    for block in (P,D):
        for S in C(block,3):
            h.add(*(E[a,b] for a,b in C(S,2)))
        for a,b,c,i,j,f in C(block,6):
            h.add(*(-E[u,v] for u,v in ((a,f),(b,f),(b,j),(c,j),(c,i))))
        for a in block:
            h.cap([neg(E[a,b]) for b in block if b!=a],5)

    # The 18-vertex contracted graph has minimum blue degree >=5,
    # because a red neighbourhood has at most 12 vertices.
    for a in D:
        h.cap([neg(E[a,b]) for b in T if b!=a],11)
    ed=[E[a,b] for a,b in C(D,2)]
    ep=[E[a,b] for a,b in C(P,2)]
    h.cap(ed+xd,budget)
    h.cap(ed+ep+xd+xp,90-yedges)
    for a,b in C(P,2):
        h.cap([h.AND((neg(E[a,y]),neg(E[b,y]))) for y in Y],12-d,E[a,b])
    for a,b in C(D,2):
        h.cap([h.AND((neg(E[a,y]),neg(E[b,y]))) for y in Y],4,E[a,b])
    # Full K5 avoidance is equivalent to hitting all red pairs in P
    # crossed with red triples in T, and forbidding red K4 in T.
    for S in C(T,4):
        h.add(*(E[a,b] for a,b in C(S,2)))
    for S in C(T,3):
        if not redcl(S):
            continue
        missed={a:h.AND(neg(E[a,b]) for b in S) for a in P}
        tri=[E[a,b] for a,b in C(S,2)]
        for a,b in C(P,2):
            h.add(*tri,E[a,b],neg(missed[a]),neg(missed[b]))

    # The least vertex p of Q sees a red suffix triangle.
    triangles=[h.AND(neg(E[a,b]) for a,b in C((P[-1],)+S,2)) for S in C(T,3)]
    h.add(*triangles)
    starts={b:h.var() for b in P}
    for b,c,i,j in C(P,4):
        h.add(-E[b,j],-E[c,j],-E[c,i],starts[b])
    for y in Y:
        h.add(*(E[a,y] for a in P))
        for a,b in C(P,2):
            h.add(-starts[b],-E[b,y],-E[a,y])
    if stage==1:
        return h,E,None,V

    # Variable physical order only where it was forgotten. Every red K4
    # in the full 25-set has least vertex <=p, and p has its required Q.
    O={}
    def earlier(a,b):
        O[a,b],O[b,a]=True,False
    for block in (P,D):
        for a,b in C(block,2):
            earlier(a,b)
    for a in P:
        for b in T:
            earlier(a,b)
    for a,b in C(T,2):
        if (a,b) not in O:
            z=h.var()
            O[a,b],O[b,a]=z,-z
    for a,b,c in C(T,3):
        h.add(neg(O[a,b]),neg(O[b,c]),O[a,c])
        h.add(O[a,b],O[b,c],neg(O[a,c]))

    # Factor all original AP6 clauses, including paths mixing D and Y.
    pairs=[(a,b) for a,b in permutations(V,2) if O[a,b] is not False]
    L={ab:h.var() for ab in pairs}
    I={ab:h.var() for ab in pairs}
    H={ab:h.var() for ab in pairs}
    for b,e in pairs:
        for a in V:
            if a==b or a==e:
                continue
            h.add(neg(O[a,b]),neg(E[a,e]),L[b,e])
            h.add(neg(O[b,a]),neg(O[a,e]),neg(E[b,a]),I[b,e])
            if (b,a) in L:
                h.add(neg(O[e,a]),neg(E[b,a]),-L[b,a],H[b,e])
    for b,c,e in permutations(V,3):
        if O[b,c] is not False and (c,e) in I and (b,e) in H:
            h.add(neg(O[b,c]),neg(O[c,e]),neg(E[b,e]),neg(E[c,e]),-I[c,e],-H[b,e])
    return h,E,O,V

def verify(E,O,V,model):
    pos={x for x in model if x>0}
    def val(v):
        return v if type(v) is bool else (v in pos if v>0 else -v not in pos)
    order=sorted(V,key=lambda b:sum(val(O[a,b]) for a in V if a!=b))
    blue=lambda a,b:val(E[a,b])
    k5=sum(not any(blue(a,b) for a,b in C(S,2)) for S in C(order,5))
    ap6=sum(all(blue(u,v) for u,v in ((a,f),(b,f),(b,e),(c,e),(c,i)))
            for a,b,c,i,e,f in C(order,6))
    assert (k5,ap6)==(0,0)
    return hex(sum(1<<j for j,(a,b) in enumerate(C(order,2)) if not blue(a,b)))

atlas=nx.graph_atlas_g()
pending={d:[g for g in atlas if len(g)==17-d] for d in (12,11,10)}
for stage in range(3):
    for d in (12,11,10):
        todo=pending[d]
        nxt=[]
        hist=Counter()
        steps=0
        local=min(begin+262,monotonic()+((10,15,20) if stage==0 else
                                         (35,35,25) if stage==1 else (43,42,38))[12-d])
        for i,g in enumerate(todo):
            if monotonic()>local:
                nxt.extend(todo[i:])
                hist['untested']+=len(todo)-i
                break
            h,E,O,V=make(d,g,stage)
            if [] in h.F:
                hist['immediate']+=1
                continue
            with Solver(name='g4',bootstrap_with=h.F,with_proof=True) as s:
                ans=limited(s,(.3,1.3,3.8)[stage])
                if ans is False:
                    k=check(h.F,s.get_proof(),(1.5,4,7)[stage])
                    if k is not None:
                        steps+=k
                        hist['checked UNSAT']+=1
                        continue
                    hist['unchecked']+=1
                elif ans is True:
                    if O is not None:
                        print("FULL 25-VERTEX WITNESS",verify(E,O,V,s.get_model()),
                              "red K5 = 0, blue AP6 = 0",flush=True)
                        raise SystemExit
                    hist['projection SAT']+=1
                else:
                    hist['unknown']+=1
            nxt.append(g)
        pending[d]=nxt
        print("p=8, exceptions",d,"stage",stage,dict(hist),"RUP additions",steps,
              "unexcluded ordinary graph types",len(nxt),"sample graph6",
              [nx.to_graph6_bytes(g,header=False).decode().strip() for g in nxt[:10]],
              "elapsed",round(monotonic()-begin,1),flush=True)
```
