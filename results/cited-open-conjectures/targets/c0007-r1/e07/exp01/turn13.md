```python
from itertools import combinations
from math import comb
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Project onto the entire strict prefix followed by the four vertices of Q.
# The first vertex of Q is still consecutive to the strict prefix. Therefore
# the *column* slots of inward passes 2 and 4 on [1,p] are exact global slots:
# every comparison defining them uses only vertices inside the cell interval.
# Do not charge a missing prefix row slot, which could be filled farther right.
#
# First compute hereditary rooted bounds, WITHOUT using the global deficit:
# M[g,h] bounds the number of vertices preceding a terminal red K_h in a
# (K_g,AP6)-avoider. These apply inside common red neighbourhoods even when
# their vertices are not consecutive in the original order.
start = monotonic()
L = {
    2:[0,0,1,3,6,10],
    3:[0,0,0,1,2,4,6,9,12,16,20,29,37],
    4:[0,0,0,0,1,2,3,5,7,9,12,15,18,22,26,30,39,47,58],
    5:[0,0,0,0,0,1,2,3,4,6,8,10,12,15,18,21,24,28,32,36,40,49,57,66,74,87]
}
M={(g,h):len(L[g])-1-h for g in (2,3,4) for h in range(g)}
M[1,0]=0
# A terminal clique of size >=g is impossible for this g.
def upper(g,h):
    return -1 if h>=g else M.get((g,h),25-h)

class F:
    def __init__(self,r,h,g,k,deficit=False,firsttri=None):
        self.p=IDPool()
        self.T=self.p.id(); self.F=-self.T
        self.C=[[self.T]]; self.cache={}
        V=self.V=tuple(range(r+h)); P=V[:r]; Q=V[r:]
        E=tuple(combinations(V,2))
        B=self.B={e:(self.F if e[0]>=r else self.p.id()) for e in E}
        def edge(i,j): return B[min(i,j),max(i,j)]
        def edges(q): return [edge(i,j) for i,j in combinations(q,2)]
        def red(q): return self.AND(-b for b in edges(q))
        if k<g:
            for q in combinations(P,k): self.cl(*edges(q))
        for q in combinations(V,g):
            if k==g or sum(i<r for i in q)<k: self.cl(*edges(q))

        def step(X,d,base):
            Y={}
            a=int(d[0]=='c')
            for v in V:
                line=[e for e in E if e[a]==v]
                if d[1]=='-': line.reverse()
                w=self.F
                for e in line:
                    Y[e]=self.AND([w,base[e]])
                    w=self.OR([w,X[e]])
            return Y
        X=B
        for d in ('r+','c-','r+'): X=step(X,d,B)
        for (i,j),w in X.items():
            for a in range(i): self.cl(-w,-B[a,j])

        # All tail heads (including members of Q) are red to [0,t].
        # More generally, if that prefix contains a red u-clique,
        # H_t cannot contain a red (g-u)-clique. For u=g-2 this
        # forces a blue clique of size at most five; for u=g-1, emptiness.
        cuts={u:self.F for u in (g-2,g-1)}
        for t in V:
            H={j:self.OR(X[b,j] for b in range(t+1,j)) for j in V[t+1:]}
            for u,old in list(cuts.items()):
                cuts[u]=self.OR([old,*(red(q+(t,)) for q in combinations(V[:t],u-1))])
                if u==g-1:
                    for z in H.values(): self.cl(-cuts[u],-z)
                else:
                    for i,j in combinations(H,2):
                        self.cl(-cuts[u],-H[i],-H[j],B[i,j])
                    self.bound(list(H.values()),5,[cuts[u]])
            if firsttri is not None and g==5 and t<r:
                if t+1==firsttri: self.cl(cuts[3])
                if t+1==firsttri-1: self.cl(-cuts[3])
        if firsttri==r+1:
            for q in combinations(P,3): self.cl(*edges(q))

        if deficit:
            assert h==4 and g==5
            end=r+1
            X1=step(B,'r+',B)
            X2=step(X1,'c-',X1)
            X3=step(X2,'r+',X2)
            present=[self.OR(X1[i,j] for i in range(j)) for j in range(2,end)]
            present += [self.OR(X3[i,j] for i in range(j)) for j in range(4,end)]
            self.bound([-x for x in present],3)

        # For a clique A and any subset J of its common red terminals,
        # its common red prefix neighbours followed by J avoid red K_(g-|A|).
        # Counting common prefix neighbours is independent of which J is used.
        for size in range(1,min(3,g-2)+1):
            for A in combinations(V,size):
                A0=tuple(a for a in A if a<r)
                A1=tuple(a for a in A if a>=r)
                root=red(A)
                if root==self.F: continue
                RP=[self.AND(-edge(a,i) for a in A) for i in P if i not in A]
                RQ={q:self.AND(-edge(a,q) for a in A0) for q in Q if q not in A1}
                prev=r+1
                for j in range(min(len(RQ),g-size-1)+1):
                    ub=upper(g-size,j)
                    if len(A0) and k-len(A0)>=1:
                        # For A containing terminals, use only A0 here.
                        ub=min(ub,upper(k-len(A0),0))
                    if ub>=min(len(RP),prev): continue
                    prev=ub
                    cnt=self.atleast(RQ.values(),j)
                    self.bound(RP,ub,[root,cnt])
                if not A0 and size==h: assert not RQ

        # A red clique of size h=g-1 must be blue-hit by every prefix
        # vertex. Prefix AP4 starts need DISTINCT terminal hits. After
        # a completed red (g-2)-clique, at most ONE start can remain,
        # since the corresponding terminal hits would otherwise be red
        # to that clique and red to one another.
        if h==g-1:
            I1=step(B,'r+',B); I2=step(I1,'c-',B)
            # I2[b,e] is exactly be,ce,cd for b<c<d<e.
            starts=[self.OR(I2[b,e] for e in P if b<e) for b in P]
            self.bound(starts,h)
            c=self.F
            for t in P:
                c=self.OR([c,*(red(q+(t,)) for q in combinations(P[:t],g-3))])
                self.bound(starts[t+1:],1,[c])

        # Every 12-subset of P contains a red triangle when Q contains
        # a red triangle (turn 11, T on the left). Enforce this also on
        # red neighbourhoods by bounding triangle-free common sets.
        if g==5 and h>=3:
            if k==3 and r>=12: self.cl()
            for a,b in combinations(P,2):
                common=[self.AND([-edge(a,i),-edge(b,i)]) for i in P if i!=a and i!=b]
                self.bound(common,11,[-edge(a,b)])
            if r>=12:
                # A red triangle in each contiguous window of length 12.
                for s in range(r-11):
                    self.cl(*(red(q) for q in combinations(P[s:s+12],3)))

    def cl(self,*ls):
        a=set(ls)
        if self.T in a or any(-i in a for i in a): return
        a.discard(self.F); self.C.append(sorted(a,key=abs))
    def OR(self,ls):
        a=set(ls)
        if self.T in a or any(-i in a for i in a): return self.T
        a.discard(self.F)
        if not a: return self.F
        if len(a)==1: return a.pop()
        k=tuple(sorted(a))
        if k not in self.cache:
            z=self.cache[k]=self.p.id()
            self.C.append([-z,*k]); self.C.extend([[z,-i] for i in k])
        return self.cache[k]
    def AND(self,ls): return -self.OR(-x for x in ls)
    def atleast(self,it,j):
        vs=tuple(it)
        if j==0:return self.T
        return self.OR(self.AND(a) for a in combinations(vs,j))
    def bound(self,ls,k,guards=()):
        ls=list(ls); k-=ls.count(self.T)
        ls=[v for v in ls if abs(v)!=self.T]
        if k>=len(ls) or self.F in guards:return
        guard=[-x for x in guards if x!=self.T]
        if k<0:self.cl(*guard);return
        for c in CardEnc.atmost(ls,k,vpool=self.p,encoding=EncType.seqcounter).clauses:
            self.C.append(guard+c)

def rup(C,proof):
    with Solver(name='m22',bootstrap_with=C) as v:
        na=0
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            q=list(map(int,w));assert q.pop()==0
            assert not v.propagate(assumptions=[-x for x in q])[0],na
            v.add_clause(q);na+=1
            if not q:return na
        assert not v.propagate()[0]
        return na

def test(r,h,g,k,budget,deficit=False,firsttri=None):
    f=F(r,h,g,k,deficit,firsttri)
    with Solver(name='g4',bootstrap_with=f.C,with_proof=True) as s:
        s.conf_budget(budget)
        ans=s.solve_limited()
        if ans is False: detail=('checked RUP',rup(f.C,s.get_proof() or []))
        elif ans is None: detail='UNKNOWN'
        else:
            pos=set(s.get_model())
            blue={e for e,x in f.B.items() if x>0 and x in pos}
            V=f.V
            rc=lambda q:all(e not in blue for e in combinations(q,2))
            assert not any(rc(q) for q in combinations(V,g))
            assert not any(rc(q) for q in combinations(V[:r],k))
            assert not any({(a,j),(b,j),(b,e),(c,e),(c,d)}<=blue
                           for a,b,c,d,e,j in combinations(V,6))
            mask=sum(1<<i for i,e in enumerate(combinations(V,2)) if e not in blue)
            detail=('rooted projection only',hex(mask))
        print("r,h,g,k,global-prefix-deficit,first-triangle =",
              (r,h,g,k,deficit,firsttri),detail,flush=True)
        return ans

for g,h in ((3,2),(4,2),(4,3)):
    r=M[g,h]
    while r>=0 and monotonic()-start<155:
        ans=test(r,h,g,g,45000)
        if ans is not False: break
        M[g,h]=r-1
        r-=1
print("certified rooted upper bounds on strict prefix size:",
      {k:v for k,v in M.items() if k[1]>=2},flush=True)

# For fixed maximal p these are necessary constraints on its actual prefix;
# a projected SAT answer cannot serve as a 25-vertex witness. Each p is
# tested separately because a deficit measured at p is not hereditary
# under arbitrary deletions.
unknown=[]
for p in (17,16,15,14,13,12,11,10,9,8):
    if monotonic()-start>215:break
    a=test(p-1,4,5,5,27000,True)
    if a is None:unknown.append(p)
for p in unknown:
    if monotonic()-start>240:break
    r=p-1
    # In a 25-avoider the first 12 vertices already contain a red triangle
    # (turn 11). The sentinel r+1 means none in the strict prefix.
    times=list(range(3,min(12,r)+1))+([r+1] if r<12 else [])
    outcomes=[]
    for t in times:
        if monotonic()-start>245:break
        outcomes.append(test(r,4,5,5,12000,True,t))
    print("first-triangle split p",p,"checked branches",outcomes.count(False),
          "of",len(times),"complete exclusion",outcomes==[False]*len(times),flush=True)
```
