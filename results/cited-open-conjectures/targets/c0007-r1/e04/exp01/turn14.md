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
    def cap(self,xs,k,guard=False):
        xs=list(xs)
        k-=sum(x is True for x in xs)
        xs=[x for x in xs if type(x) is not bool]
        if k<0:
            self.add(guard)
        elif k<len(xs):
            f=CardEnc.atmost(xs,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(f.nv,self.n)
            for row in f.clauses:
                self.add(guard,*row)
    def exact(self,xs,k):
        xs=list(xs)
        self.cap(xs,k)
        self.cap([neg(x) for x in xs],len(xs)-k)

def run(F,sec,checksec):
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        t=Timer(sec,s.interrupt)
        t.daemon=True
        t.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            t.cancel()
            t.join()
            s.clear_interrupt()
        if ans is True:
            pos={x for x in s.get_model() if x>0}
            assert all(any((x in pos if x>0 else -x not in pos) for x in c) for c in F)
            return 'SAT',0
        if ans is None:
            return 'unknown',0
        proof=s.get_proof()
    deadline=monotonic()+checksec
    k=0
    with Solver(name='m22',bootstrap_with=F) as s:
        for line in chain(proof,['0']):
            if line.startswith('d'):
                continue
            if k%128==0 and monotonic()>deadline:
                return 'unchecked',k
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if s.propagate(assumptions=[-x for x in c])[0]:
                return 'unchecked',k
            k+=1
            if not c:
                return 'checked',k
            s.add_clause(c)
    raise AssertionError

# T=(p,25]. An exception sees no blue edge from [1,p]. If that
# prefix contains a red triangle, all exceptions form a blue clique.
# Every blue K5 entirely in T has an exceptional greatest vertex:
# the other four edges of the truncated AP5 are present, so an
# ordinary greatest vertex would supply a sixth vertex from [1,p].
#
# Test two extrema of this same split:
#   p=10, prefix contains red K4: n=15 suffix, no exceptions.
#   p=8, prefix contains red triangle: n=17, 3..5 exceptions (turn 12).
# In the second case a red neighbourhood in T has <=11 vertices:
# a triangle-free red neighbourhood of size 12 needs >=7 exceptions
# by turn 12. An exceptional vertex has red degree <=9 because ALL
# its red neighbours are ordinary and the ordinary K3/AP5 bound is 10.
# In both cases the minimum blue degree is exactly five, by peeling:
# delta>=5, while e(T)<=3n-6+d < 3n. Its attaining vertex v is
# ordinary (an exceptional vertex would have degree >=7 at n=17).
# R=N_red(v) therefore has 9 or 11 vertices; Y=N_blue(v) has 5.

def ordered_core(h,R,E,M):
    for T in C(R,3):
        h.add(*(E[ab] for ab in C(T,2)))
    for a,b,c,d,e,f in C(R,6):
        h.add(-E[a,f],-E[b,f],-E[b,e],-E[c,e],-E[c,d])
    for b,c,d,e,f in C(R,5):
        h.add(M[f],-E[b,f],-E[b,e],-E[c,e],-E[c,d])
    for a,b in C(R,2):
        h.add(neg(M[a]),neg(M[b]),E[a,b])
    for b in R:
        neigh=[(a,E[min(a,b),max(a,b)]) for a in R if a!=b]
        h.cap([-z for a,z in neigh],5)
        h.cap([h.AND((neg(M[a]),-z)) for a,z in neigh],4)

bounds={}
impossible=set()
for n,r in [(9,0),(11,3),(11,4),(11,5)]:
    R=tuple(range(n))
    # Bounds 19 and 29 were certified in turn 13. In a marked row
    # every red neighbour in R is ordinary, so its blue degree in R
    # is >=n-5 instead of n-6.
    lo=max(19 if n==9 else 29,(n*(n-6)+r+1)//2)
    if r==0:
        lo=max(lo,(n*(n-5)+1)//2)
    h=CNF()
    E={ab:h.var() for ab in C(R,2)}
    M={a:(h.var() if r else False) for a in R}
    h.exact(M.values(),r)
    ordered_core(h,R,E,M)
    status,k=run(h.F,3,5)
    if status=='checked':
        impossible.add((n,r))
        print("ordered neighbourhood impossible",n,r,"proof additions",k,flush=True)
        continue
    for budget in range(lo,3*n-6+r+1):
        H=CNF()
        H.n=h.n
        H.F=h.F.copy()
        H.cap(E.values(),budget)
        status,k=run(H.F,4,6)
        if status!='checked':
            break
        lo=budget+1
        print("ordered neighbourhood",n,r,"budget",budget,"excluded; proof",k,flush=True)
    bounds[n,r]=lo
    print("ordered neighbourhood",n,"marks",r,"certified minimum >=",lo,
          "boundary test",status,flush=True)

graphs=[g for g in nx.graph_atlas_g() if len(g)==5]
def types(n,d):
    for g in graphs:
        yedges=set(tuple(sorted(ab)) for ab in g.edges())
        autos=[z for z in permutations(range(5))
               if {tuple(sorted((z[a],z[b]))) for a,b in yedges}==yedges]
        for ey in range(min(5,d)+1):
            r=d-ey
            if n==17 and r not in (3,4,5):
                continue
            if (n-6,r) in impossible:
                continue
            for M in C(range(5),ey):
                if M!=min(tuple(sorted(z[a] for a in M)) for z in autos):
                    continue
                if any(ab not in yedges for ab in C(M,2)):
                    continue
                # No red K4. No blue K5 with v and four ordinary vertices
                # of Y; nor a blue K6 with v and all five vertices.
                if any(not any(ab in yedges for ab in C(T,2)) for T in C(range(5),4)):
                    continue
                if len(yedges)==10:
                    continue
                if any(all(ab in yedges for ab in C(T,2))
                       for T in C([a for a in range(5) if a not in M],4)):
                    continue
                yield nx.to_graph6_bytes(g,header=False).decode().strip(),M,r

def formula(n,d,typ,detail):
    code,ym,r=typ
    g=nx.from_graph6_bytes(code.encode())
    R=tuple(range(n-6))
    Y=tuple(range(5))
    h=CNF()
    blue={(b,y):h.var() for b in R for y in Y}
    marks={b:(h.var() if detail and r else b<r) for b in R}
    if detail:
        h.exact(marks.values(),r)
    def redcl(T):
        return not any(g.has_edge(a,b) for a,b in C(T,2))
    budget=3*n-6+d-5-g.number_of_edges()
    h.cap(blue.values(),budget-bounds[len(R),r])
    for y in Y:
        col=[blue[b,y] for b in R]
        req=(n-10 if y in ym else 5)-1-g.degree(y)
        h.cap([-z for z in col],len(R)-req)
        if y in ym:
            for b in R:
                h.add(neg(marks[b]),blue[b,y])
    for y,z in C(Y,2):
        if g.has_edge(y,z):
            continue
        ys=[a for a in Y if a not in (y,z) and redcl((a,y,z))]
        hit={b:h.AND((-blue[b,y],-blue[b,z])) for b in R}
        h.cap(hit.values(),5-len(ys))
        h.cap([h.AND((w,neg(marks[b]))) for b,w in hit.items()],
              4-sum(a not in ym for a in ys))
    for T in C(Y,3):
        if redcl(T):
            for b in R:
                h.add(*(blue[b,y] for y in T))
    if not detail:
        # Sort rows ONLY within each mark class of the unordered relaxation.
        for a,b in zip(R,R[1:]):
            if marks[a]!=marks[b]:
                continue
            eq=True
            for y in Y:
                x,z=blue[a,y],blue[b,y]
                h.add(neg(eq),-x,z)
                nxt=h.var()
                h.add(neg(eq),x,z,nxt)
                h.add(neg(eq),-x,-z,nxt)
                eq=nxt
        return h.F

    E={ab:h.var() for ab in C(R,2)}
    ordered_core(h,R,E,marks)
    h.cap([*E.values(),*blue.values()],budget)
    for a,b in C(R,2):
        for y,z in C(Y,2):
            if not g.has_edge(y,z):
                h.add(E[a,b],blue[a,y],blue[a,z],blue[b,y],blue[b,z])
        # Ordinary common red neighbours of red ab form a blue clique
        # of size <=4; v is one of them.
        cr=[h.AND((-E[min(a,c),max(a,c)],-E[min(b,c),max(b,c)]))
            for c in R if c not in (a,b)]
        # cr is empty of true entries when ab is red, by triangle-freeness.
        cy=[h.AND((-blue[a,y],-blue[b,y])) for y in Y]
        h.cap(cy,4,E[a,b])
        h.cap([z for y,z in enumerate(cy) if y not in ym],3,E[a,b])
    for b in R:
        h.cap([-E[min(a,b),max(a,b)] for a in R if a!=b]+[-blue[b,y] for y in Y],
              n-1-5-1)
        if r:
            h.cap([-E[min(a,b),max(a,b)] for a in R if a!=b]+[-blue[b,y] for y in Y],
                  8,neg(marks[b]))
    return h.F

cases=[(15,0),(17,3),(17,4),(17,5)]
pending={case:list(types(*case)) for case in cases}
for detail in (False,True):
    for n,d in cases:
        todo=pending[n,d]
        nxt=[]
        hist=Counter()
        ks=0
        local=min(begin+260,monotonic()+(21 if not detail else 40))
        for i,typ in enumerate(todo):
            if monotonic()>local:
                nxt.extend(todo[i:])
                hist['not run']+=len(todo)-i
                break
            F=formula(n,d,typ,detail)
            if [] in F:
                hist['immediate']+=1
                continue
            status,k=run(F,1.8 if detail else .55,3 if detail else 1.8)
            hist[status]+=1
            if status=='checked':
                ks+=k
            else:
                nxt.append(typ)
        pending[n,d]=nxt
        print("suffix",n,"exceptions",d,"ordered neighbourhood" if detail else "cut only",
              "tests",dict(hist),"RUP additions",ks,"remaining types",len(nxt),
              "sample",nxt[:4],flush=True)

print("p=10 with prefix red K4:",
      "excluded" if not pending[15,0] else "not excluded",
      "; p=8 with prefix red triangle: remaining exception counts",
      [d for d in (3,4,5) if pending[17,d]],flush=True)
```
