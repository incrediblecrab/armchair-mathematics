```python
from itertools import combinations as C, chain
from collections import Counter
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

begin = monotonic()

def limited(s, sec):
    t = Timer(max(.01, sec), s.interrupt)
    t.daemon = True
    t.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def rup(F, proof, sec):
    end = monotonic()+sec
    k = 0
    with Solver(name='m22', bootstrap_with=F) as s:
        for line in chain(proof, ['0']):
            if line.startswith('d'):
                continue
            if k%128==0 and monotonic()>end:
                return None
            row = list(map(int,line.split()))
            assert row[-1]==0
            c = row[:-1]
            if s.propagate(assumptions=[-x for x in c])[0]:
                return None
            k += 1
            if not c:
                return k
            s.add_clause(c)

class Form:
    def __init__(self):
        self.F = []
        self.n = 0
    def var(self):
        self.n += 1
        return self.n
    def cap(self,xs,k):
        xs = list(xs)
        if k<0:
            self.F.append([])
        elif k<len(xs):
            f=CardEnc.atmost(xs,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,f.nv)
            self.F.extend(f.clauses)
    def OR(self,xs):
        xs=list(xs)
        z=self.var()
        self.F.append([-z,*xs])
        self.F.extend([-x,z] for x in xs)
        return z

# Prefix contraction specialized to the maximal-minimum-Q split:
# replace [1,p] by ONE first vertex z, blue to f iff some vertex of
# [1,p] sees f in blue. Any blue AP6 using z lifts, since its least
# vertex has just one path edge. A red K4 using z would require a
# red triangle completely red to [1,p], impossible if [1,p] contains
# a red pair. All other red K4 are excluded by maximality of p.
# Thus for p=7 a witness would give a 19-vertex K4/AP6 avoider.
# For p<=6, the strict suffix already has at least 19 vertices.
# Test the 19-vertex obstruction independently of the reported bound.

def base(n,k,length):
    h=Form()
    V=tuple(range(n))
    E={ab:h.var() for ab in C(V,2)}  # positive = blue
    h.F.extend([E[ab] for ab in C(T,2)] for T in C(V,k))
    if length==6:
        h.F.extend([-E[a,f],-E[b,f],-E[b,e],-E[c,e],-E[c,d]]
                   for a,b,c,d,e,f in C(V,6))
    else:
        h.F.extend([-E[b,f],-E[b,e],-E[c,e],-E[c,d]]
                   for b,c,d,e,f in C(V,5))
    return h,E,V

# Compute the exact small neighbourhood minima used in the test. For
# red-triangle-free/AP6-free graphs every red degree <=5. A timeout
# never increases a lower bound. The AP5 version has red degrees <=4.
lower={6:{},5:{}}
for length in (6,5):
    for n in range(1,13 if length==6 else 11):
        bound=max(0,n*(n-1)//2-n*n//4,(n*(n-length)+1)//2)
        while n>=6:
            h,E,V=base(n,3,length)
            h.cap(E.values(),bound)
            for i in V:
                h.cap([ -v for ab,v in E.items() if i in ab],length-1)
            with Solver(name='g4',bootstrap_with=h.F,with_proof=True) as s:
                ans=limited(s,2)
                if ans is True or ans is None:
                    break
                steps=rup(h.F,s.get_proof(),4)
                if steps is None:
                    break
            bound+=1
            if bound>sum(max(n-i,0) for i in range(1,length-1)):
                break
        lower[length][n]=bound
print("Certified blue-edge lower bounds, triangle-free red neighbourhoods:",lower,flush=True)

# On 19 vertices the four-pass cap is 66. Red neighbourhood size <=12:
# on 13 vertices triangle-free red implies >=46 blue edges but AP6 allows
# only 42. Hence min blue degree >=6 and <=floor(132/19)=6. For a
# degree-six vertex v, R=N_red(v) has size 12, Y=N_blue(v) size 6.
# Enumerate Y up to unordered isomorphism. First use only the cross-cut:
# its rows may not miss a red triangle, and the common red neighbours
# of a red pair (including those inside Y) form a blue clique of size <=5.
# Then, if necessary, restore the ORDERED twelve-vertex graph R and all
# red-K4 clauses. Relaxing the positions of Y and v is sound for UNSAT.
R=tuple(range(12))
Y=tuple(range(12,18))
graphs=[g for g in nx.graph_atlas_g() if len(g)==6]
def make19(g, detailed):
    h=Form()
    cols={(b,y):h.var() for b in R for y in Y}
    def yblue(a,b):
        return g.has_edge(a-12,b-12)
    m=g.number_of_edges()
    def redcl(T):
        return not any(yblue(a,b) for a,b in C(T,2))
    if any(redcl(t) for t in C(Y,4)) or any(all(yblue(a,b) for a,b in C(t,2)) for t in C(Y,5)):
        h.F.append([])
        return h
    h.cap(cols.values(),66-6-m-lower[6][12])
    for y in Y:
        h.cap([-cols[b,y] for b in R],12-(5-g.degree(y-12)))
    for a,b in C(Y,2):
        if not yblue(a,b):
            rem=sum(redcl((a,b,c)) for c in Y if c!=a and c!=b)
            h.cap([-h.OR((cols[i,a],cols[i,b])) for i in R],5-rem)
    for T in C(Y,3):
        if redcl(T):
            h.F.extend([cols[b,y] for y in T] for b in R)
    if not detailed:
        # Rows are interchangeable in this relaxation: lexicographic
        # comparison using the first differing bit, MSB first.
        for a,b in zip(R,R[1:]):
            equal=None
            for y in Y:
                x,z=cols[a,y],cols[b,y]
                guard=[] if equal is None else [-equal]
                h.F.append([*guard,-x,z])
                nxt=h.var()
                h.F.extend(([*guard,x,z,nxt],[*guard,-x,-z,nxt]))
                equal=nxt
        return h
    E={ab:h.var() for ab in C(R,2)}
    h.F.extend([E[ab] for ab in C(T,2)] for T in C(R,3))
    h.F.extend([-E[a,f],-E[b,f],-E[b,e],-E[c,e],-E[c,d]] for a,b,c,d,e,f in C(R,6))
    for b in R:
        h.cap([-v for ab,v in E.items() if b in ab],5)
    h.cap([*E.values(),*cols.values()],66-6-m)
    for a,b in C(Y,2):
        if not yblue(a,b):
            h.F.extend([E[i,j],cols[i,a],cols[i,b],cols[j,a],cols[j,b]] for i,j in C(R,2))
    return h

unresolved=graphs
for detailed in (False,True):
    new=[]
    hist=Counter()
    totalsteps=0
    for i,g in enumerate(unresolved):
        if monotonic()-begin>115:
            new.extend(unresolved[i:])
            break
        h=make19(g,detailed)
        if [] in h.F:
            hist['immediate']+=1
            continue
        with Solver(name='g4',bootstrap_with=h.F,with_proof=True) as s:
            ans=limited(s,1.1 if detailed else .35)
            k=rup(h.F,s.get_proof(),2.5) if ans is False else None
        if k is not None:
            hist['checked UNSAT']+=1
            totalsteps+=k
        else:
            hist['projection SAT' if ans else 'unresolved']+=1
            new.append(g)
    unresolved=new
    print("19-vertex min-degree projection, detailed",detailed,dict(hist),
          "RUP additions",totalsteps,"remaining graph6 types",
          [nx.to_graph6_bytes(g,header=False).decode().strip() for g in new],flush=True)
if not unresolved:
    print("Independent 19-vertex exclusion: contraction rules out every p<=7.",flush=True)
else:
    print("Contraction excludes p<=7 conditional on the supplied 19-vertex upper bound;", 
          "independent check has",len(unresolved),"unexcluded neighbourhood types.",flush=True)

# Second consequence of exactly the same contraction: if [1,p] contains
# a red K4 then z sees EVERY strict-suffix vertex in blue. The suffix must
# avoid the four edges bf,be,ce,cd on b<c<d<e<f. Test the threshold 15.
# Deg>=5 follows from the checked 10-vertex K3/truncated-AP5 exclusion
# of turn 12 (repeat below). Peeling in the order rightmost, topmost,
# rightmost has capacities 14,13,12. At >=38 edges at most one of the
# 39 slots is unused. Encode the passes exactly for propagation.
h10,E10,V10=base(10,3,5)
with Solver(name='g4',bootstrap_with=h10.F,with_proof=True) as s:
    assert s.solve() is False
    k=rup(h10.F,s.get_proof(),12)
    assert k is not None
    print("10-vertex K3/truncated-AP5 RUP additions",k,flush=True)
h,E,V=base(15,4,5)
for b in V:
    h.cap([-v for ab,v in E.items() if b in ab],9)
active=dict(E)
slots=[]
for step in range(3):
    left={}
    group=0 if step!=1 else 1
    for j in V:
        ablist=[ab for ab in active if ab[group]==j]
        ablist.sort(key=lambda t:t[1-group],reverse=(group==0))
        if not ablist:
            continue
        vals=[active[ab] for ab in ablist]
        prev=vals[0]
        for ab,cur in zip(ablist[1:],vals[1:]):
            z=h.var()
            h.F.extend(([-z,prev],[-z,cur],[-prev,-cur,z]))
            left[ab]=z
            prev=h.OR((prev,cur))
        slots.append(prev)
    active=left
assert len(slots)==39
h.F.extend([-v] for v in active.values())
h.cap([-v for v in slots],1)
proofsum=0
with Solver(name='g4',bootstrap_with=h.F,with_proof=True) as s:
    ans=limited(s,12)
    whole=rup(h.F,s.get_proof(),18) if ans is False else None
    if ans:
        pos={z for z in s.get_model() if z>0}
        blue={ab for ab,z in E.items() if z in pos}
        assert not any(all(ab not in blue for ab in C(T,2)) for T in C(V,4))
        assert not any(all(ab in blue for ab in ((b,f),(b,e),(c,e),(c,d)))
                       for b,c,d,e,f in C(V,5))
        print("15-vertex suffix SAT only, red mask",
              hex(sum(1<<(z-1) for ab,z in E.items() if ab not in blue)),flush=True)
if whole is not None:
    print("15-vertex all-ordinary suffix excluded; RUP additions",whole,
          "so prefix red K4 forces p>=11.",flush=True)
elif ans is not True:
    # Exhaustive disjoint split: no missing slot, or its unique position.
    hist=Counter()
    bad=[]
    for i in range(-1,len(slots)):
        if monotonic()-begin>259:
            break
        units=slots if i==-1 else [-slots[i]]
        F=h.F+[[v] for v in units]
        with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
            ans=limited(s,2.1)
            k=rup(F,s.get_proof(),4) if ans is False else None
        if k is not None:
            hist['checked excluded']+=1
            proofsum+=k
            bad.append(i)
        else:
            hist['projection SAT' if ans else 'unresolved']+=1
    print("15-vertex all-ordinary suffix, missing-slot split",dict(hist),
          "checked indices (-1=none)",bad,"RUP additions",proofsum,
          "untested",40-sum(hist.values()),flush=True)
```
