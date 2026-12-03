```python
from itertools import combinations
from collections import Counter
from time import monotonic
from math import comb
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Treat an entire cut at once. If either end block T of length 12 is
# red-triangle-free, the opposite 13 vertices contain a red triangle Q.
# Moreover, if the red triangles of that 13-set all contain a common
# vertex v, deleting v leaves another member of the exact 12-catalogue.
# Otherwise, for EVERY v some red triangle avoids v. These alternatives
# are exhaustive. First test which ordered T admit even a separated Q.
# For hard cases keep the full order, exact path constraints, the peeling
# deficit, and maximal-p. Never apply order reversal as a graph symmetry.

start=monotonic()
E12=tuple(combinations(range(12),2))
def card(C,pool,ls,k,guard=()):
    if k>=len(ls): return
    if k<0:
        C.append(list(guard));return
    C.extend([*guard,*q] for q in
             CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
def catalogue():
    p=IDPool()
    b={e:p.id() for e in E12}
    C=[[b[e] for e in combinations(q,2)] for q in combinations(range(12),3)]
    for a,h,c,d,e,f in combinations(range(12),6):
        C.append([-b[a,f],-b[h,f],-b[h,e],-b[c,e],-b[c,d]])
    for i in range(12): card(C,p,[-v for e,v in b.items() if i in e],5)
    card(C,p,list(b.values()),38)
    card(C,p,[-v for v in b.values()],29)
    out=[]
    with Solver(name='g4',bootstrap_with=C) as s:
        while s.solve():
            m=set(s.get_model())
            out.append(sum(1<<j for j,v in enumerate(b.values()) if v not in m))
            s.add_clause([(-v if v in m else v) for v in b.values()])
        # Check catalogue completeness independently by RUP below.
    C.extend([[v if w>>j&1 else -v for j,v in enumerate(b.values())] for w in out])
    with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
        assert not s.solve()
        cnt=rup(C,s.get_proof() or [])
    print("catalogue",Counter(66-w.bit_count() for w in out),"closing RUP",cnt,flush=True)
    return sorted(out)

def rup(C,proof):
    with Solver(name='m22',bootstrap_with=C) as s:
        n=0
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            q=list(map(int,w));assert q.pop()==0
            assert not s.propagate(assumptions=[-a for a in q])[0],n
            s.add_clause(q);n+=1
            if not q:return n
        assert not s.propagate()[0]
        return n

class CNF:
    def __init__(self):
        self.p=IDPool();self.T=self.p.id();self.F=-self.T
        self.C=[[self.T]];self.mem={}
    def cl(self,*ls):
        a=set(ls)
        if self.T in a or any(-i in a for i in a):return
        a.discard(self.F)
        self.C.append(sorted(a,key=abs))
    def OR(self,ls):
        a=set(ls)
        if self.T in a or any(-i in a for i in a):return self.T
        a.discard(self.F)
        if not a:return self.F
        if len(a)==1:return a.pop()
        k=tuple(sorted(a))
        if k not in self.mem:
            z=self.mem[k]=self.p.id()
            self.C.append([-z,*k]);self.C.extend([[z,-i] for i in k])
        return self.mem[k]
    def AND(self,ls):return -self.OR(-x for x in ls)
    def bound(self,ls,k,guard=()):
        k-=ls.count(self.T)
        card(self.C,self.p,[x for x in ls if abs(x)!=self.T],k,guard)

def mini(mask,right,h=3):
    f=CNF()
    n=12+h;V=tuple(range(n))
    A=V[:h] if right else V[12:]
    U=V[h:] if right else V[:12]
    B={e:f.F if mask>>i&1 else f.T for i,e in enumerate(combinations(U,2))}
    for e in combinations(A,2):B[e]=f.F
    for i in U:
        for j in A:B[min(i,j),max(i,j)]=f.p.id()
    # Existing maximal-clique constraints only: fixed red clique A,
    # triangle-free U. Test every cross red K5 exactly.
    for q in combinations(V,5):
        if len(set(q)&set(A))>=3:f.cl(*(B[e] for e in combinations(q,2)))
    for a,b,c,d,e,j in combinations(V,6):
        f.cl(-B[a,j],-B[b,j],-B[b,e],-B[c,e],-B[c,d])
    return f

# Reuse one formula per orientation for the mini tests. Guarding the
# known 12-set by input units saves repeated enumeration of six-sets.
def mini_all(words,right,h):
    f=CNF()
    V=tuple(range(12+h))
    A=V[:h] if right else V[12:]
    U=V[h:] if right else V[:12]
    B={e:(f.F if e[0] in A and e[1] in A else f.p.id()) for e in combinations(V,2)}
    for q in combinations(V,5):
        if len(set(q)&set(A))>=3:f.cl(*(B[e] for e in combinations(q,2)))
    for a,b,c,d,e,j in combinations(V,6):
        f.cl(-B[a,j],-B[b,j],-B[b,e],-B[c,e],-B[c,d])
    # For checked exclusions use a single proof for the disjunction of
    # ALL negatively classified catalogue entries, not assumption proofs.
    yes=[];no=[]
    Uedges=[B[e] for e in combinations(U,2)]
    with Solver(name='g4',bootstrap_with=f.C) as s:
        for mask in words:
            units=[-v if mask>>i&1 else v for i,v in enumerate(Uedges)]
            (yes if s.solve(assumptions=units) else no).append(mask)
    proofsize=0
    if no:
        tags=[]
        for mask in no:
            g=f.p.id();tags.append(g)
            for i,v in enumerate(Uedges):f.cl(-g,-v if mask>>i&1 else v)
        f.cl(*tags)
        with Solver(name='g4',bootstrap_with=f.C,with_proof=True) as s:
            assert not s.solve()
            proofsize=rup(f.C,s.get_proof() or [])
    print("T on",("right" if right else "left"),"separated red clique",h,
          "feasible",len(yes),"excluded",len(no),"batch RUP",proofsize,flush=True)
    return yes

def full(words,right,k4words):
    f=CNF()
    V=tuple(range(25))
    U=V[13:] if right else V[:12]
    S=V[:13] if right else V[12:]
    E=tuple(combinations(V,2))
    B=f.B={e:f.p.id() for e in E}
    def red(q):return f.AND(-B[e] for e in combinations(q,2))
    tags={}
    for mask in words:
        g=tags[mask]=f.p.id()
        for i,e in enumerate(combinations(U,2)):f.cl(-g,-B[e] if mask>>i&1 else B[e])
    f.cl(*tags.values())
    for q in combinations(V,5):
        if len(set(q)&set(U))<=2:f.cl(*(B[e] for e in combinations(q,2)))
    for q in combinations(U,3):f.cl(*(B[e] for e in combinations(q,2)))
    # Exact suffix-triangle cover alternative and red K4 existence.
    tr={q:red(q) for q in combinations(S,3)}
    f.cl(*tr.values())
    cover=f.OR(f.AND(-v for q,v in tr.items() if i not in q) for i in S)
    rk4=f.OR(red(q) for q in combinations(S,4))
    f.cl(-rk4,*(tags[w] for w in k4words))
    def scan(X,d):
        Y={}
        for i in V:
            line=[e for e in E if e[int(d[0]=='c')]==i]
            if d[1]=='-':line.reverse()
            a=f.F
            for e in line:
                Y[e]=a;a=f.OR([a,X[e]])
        return Y
    def step(X,d,base):
        R=scan(X,d)
        return {e:f.AND([base[e],R[e]]) for e in E}
    X=B
    for d in ('r+','c-','r+'):X=step(X,d,B)
    W=X
    X=step(X,'c-',B)
    for x in X.values():f.cl(-x)
    for ds in (('r+','c-','r+','c+'),('c+','r-','c+','r+')):
        slots=[];X=B
        for h,d in enumerate(ds):
            a=int(d[0]=='c')
            slots.extend(f.OR(X[e] for e in E if e[a]==i) for i in V)
            if h<3:X=step(X,d,X)
        # No manual index ranges: structurally empty slots simplify away.
        ss=[s for s in slots if s!=f.F]
        assert len(ss)==90
        f.bound([-s for s in ss],3)
    tri=f.F;k4=f.F
    for t in V:
        tri=f.OR([tri,*(red(q+(t,)) for q in combinations(V[:t],2))])
        k4=f.OR([k4,*(red(q+(t,)) for q in combinations(V[:t],3))])
        H={j:f.OR(W[b,j] for b in range(t+1,j)) for j in V[t+1:]}
        for h in H.values():f.cl(-k4,-h)
        for i,j in combinations(H,2):f.cl(-tri,-H[i],-H[j],B[i,j])
        f.bound(list(H.values()),5,[-tri])
    for i in V:
        inc=[x for e,x in B.items() if i in e]
        f.bound([-x for x in inc],18);f.bound(inc,16)
    for i in S:
        cross=[B[min(i,j),max(i,j)] for j in U]
        f.bound(cross,5)
        for mask,g in tags.items():
            if mask.bit_count()==28:f.bound(cross,4,[-g])
    # Lex-maximal least vertex, in zero-based indexing. Do not rely on
    # the reported restricted p-range: group all possible p.
    suffix=f.F
    pbranch={}
    for i in reversed(V):
        local=f.OR(red((i,)+q) for q in combinations(V[i+1:],3))
        pbranch[i+1]=f.AND([local,-suffix])
        suffix=f.OR([suffix,local])
    f.cl(suffix) # even an arbitrary 19-subset forces red K4.
    return f,cover,rk4,pbranch

def counts(B,model):
    pos=set(model);blue={e for e,v in B.items() if v in pos}
    V=tuple(range(25))
    m=sum(1<<j for j,e in enumerate(combinations(V,2)) if e not in blue)
    r=sum(all(e not in blue for e in combinations(q,2)) for q in combinations(V,5))
    a=sum({(i,f),(h,f),(h,e),(c,e),(c,d)}<=blue for i,h,c,d,e,f in combinations(V,6))
    return hex(m),len(blue),r,a

words=catalogue()
phases=[]
for right in (False,True):
    yes=mini_all(words,right,3)
    if yes:
        yes4=mini_all(yes,right,4)
        phases.append((right,yes,yes4))
for right,yes,yes4 in phases:
    if monotonic()-start>235:break
    f,cover,rk4,p=full(yes,right,yes4)
    ranges=[(1,7),(8,8),(9,12),(13,17),(18,25)]
    groups=[(a,b,f.OR(p[i] for i in range(a,b+1))) for a,b in ranges]
    jobs=[("all",[])]+[(("cover",x),[cover if x else -cover]) for x in (False,True)]
    jobs += [((a,b),[g]) for a,b,g in groups]
    for key,units in jobs:
        if monotonic()-start>245:break
        C=f.C+[[u] for u in units]
        with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
            s.conf_budget(30000)
            res=s.solve_limited()
            if res is True:
                cert=counts(f.B,s.get_model());assert cert[-2:]==(0,0)
                print("25-vertex witness",cert,flush=True);raise SystemExit
            if res is False:
                print("checked full branch",right,key,"RUP",rup(C,s.get_proof() or []),flush=True)
                if key=="all":break
            else:
                print("UNKNOWN full branch",right,key,flush=True)
```
