```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import product, combinations, islice
from math import gcd, lcm, comb
from time import monotonic
import numpy as np
import sympy as S
from scipy.optimize import linprog
from pysat.solvers import Solver

# Exhaust all denominators in the two original seed stars. A "star" here
# means bases using only rhombi tight at the seed, with unrestricted new
# integral boundary. Previous half-residue tests did not cover orders 3,4,6,8.
start = monotonic()
end = start+267
P = 2147483647

class Grid:
    def __init__(self,n):
        self.n=n
        pts=[(i,j) for i in range(n+1) for j in range(i+1)]
        def ref(p):
            return {(n,0):(n-1,0),(n,n):(n,n-1)}.get(p,p)
        bd=[p for p in pts if p!=(0,0) and ref(p)==p and (p[0]==n or p[1] in (0,p[0]))]
        inside=[p for p in pts if 0<p[1]<p[0]<n]
        self.B,self.d,self.cells=len(bd),len(inside),bd+inside
        self.ix={p:self.cells.index(ref(p)) for p in pts if p!=(0,0)}
        rows=[]
        for u,v in [((1,0),(1,1)),((0,1),(1,1)),((1,0),(0,-1))]:
            for i,j in pts:
                qq=[(i,j),(i+u[0],j+u[1]),(i+v[0],j+v[1]),
                    (i+u[0]+v[0],j+u[1]+v[1])]
                if all(0<=b<=a<=n for a,b in qq):
                    r=[0]*len(self.cells)
                    for w,c in zip(qq,(-1,1,1,-1)):
                        if w!=(0,0): r[self.ix[w]]+=c
                    rows.append(r)
        self.R=np.array(rows,np.int64)
        self.A=self.R[:,self.B:]
        assert 2**self.d<P and max((self.A**2).sum(axis=1))<=4
    def hive(self,l,t):
        return np.array([sum(l[:i])+sum(sum(row[:j]) for row in t[:i])
                         for i,j in self.cells],np.int64)
    def parts(self,h):
        def at(i,j):
            return 0 if (i,j)==(0,0) else int(h[self.ix[i,j]])
        n=self.n
        b=(tuple(at(i,0)-at(i-1,0) for i in range(1,n+1)),
           tuple(at(n,j)-at(n,j-1) for j in range(1,n+1)),
           tuple(at(i,i)-at(i-1,i-1) for i in range(1,n+1)))
        assert all(min(a)>=0 and a==tuple(sorted(a,reverse=True)) for a in b)
        return b

def canon(A):
    return tuple(sorted({tuple(-x for x in r) if next(x for x in r if x)<0 else tuple(r)
                         for r in A if any(r)}))

def exactrank(A,d):
    for k in range(d):
        i=next((i for i,r in enumerate(A) if r[k]),None)
        if i is None: return False
        p=A[i]
        B=[]
        for j,r in enumerate(A):
            if i==j: continue
            if r[k]:
                g=gcd(p[k],r[k])
                t=tuple((p[k]//g)*x-(r[k]//g)*y for x,y in zip(r,p))
                g=gcd(*t)
                if g: B.append(tuple(x//g for x in t))
            else: B.append(r)
        A=B
    return True

@lru_cache(maxsize=40000)
def residues(d,A,D):
    if not d: return frozenset([()])
    if len(A)<d: return frozenset()
    if d==1: return frozenset((x,) for (a,) in A for x in range(0,D,D//gcd(a,D)))
    sizes=[sum(bool(r[j]) for r in A) for j in range(d)]
    j=min(range(d),key=sizes.__getitem__)
    U=sorted((r for r in A if r[j]),key=lambda r:(min(abs(x) for x in r if x),sum(map(bool,r)),r))
    Z=[r for r in A if not r[j]]
    ans=set()
    for i,r in enumerate(U):
        B=Z+U[i+1:]
        if len(B)<d-1: break
        k=min((k for k in range(d) if r[k]),key=lambda k:(abs(r[k]),sizes[k],k))
        a=r[k]
        rr=r[:k]+r[k+1:]
        def elim(b):
            g=gcd(a,b[k])
            return tuple((a//g)*x-(b[k]//g)*y for x,y in zip(b[:k]+b[k+1:],rr))
        C=canon(elim(b) for b in B)
        g=gcd(a,D)
        e=D//g
        inv=pow(a//g,-1,e) if e>1 else 0
        for v in residues(d-1,C,D):
            t=-sum(x*y for x,y in zip(rr,v))
            if t%g: continue
            for x in range(((t//g)*inv)%e,D,e):
                w=v[:k]+(x,)+v[k:]
                if w not in ans and (g==1 or exactrank([r]+[b for b in B if sum(z*y for z,y in zip(b,w))%D==0],d)):
                    ans.add(w)
    return frozenset(ans)

def rational(x):
    v=[Fraction(float(z)).limit_denominator(100000) for z in x]
    q=lcm(*(t.denominator for t in v))
    a=[int(t*q) for t in v]
    assert max([q]+list(map(abs,a)))<10**9
    return np.array(a,np.int64),q

def null(A,d):
    E={}
    for r in A.tolist():
        for j in range(d):
            a=r[j]%P
            if not a: continue
            if j not in E:
                inv=pow(a,-1,P)
                E[j]=[x*inv%P for x in r]
                break
            for k in range(j+1,d): r[k]=(r[k]-a*E[j][k])%P
            r[j]=0
    N=[]
    for f in range(d):
        if f in E: continue
        v=[0]*d
        v[f]=1
        for j in sorted(E,reverse=True):
            v[j]=-sum(a*b for a,b in zip(E[j][j+1:],v[j+1:]))%P
        N.append(np.array(v,np.int64))
    return N

def tableaux(b):
    l,m,v=b
    m=tuple(x for x in m if x)
    k=len(m)
    def rec(i,u,prev,t):
        if i==len(l):
            if u==m: yield t
            return
        s=v[i]-l[i]
        cap=[min(m[j]-u[j],u[j-1]-u[j] if j else s) for j in range(k)]
        def row(j,left,r):
            if j==k:
                if not left: yield from rec(i+1,tuple(a+x for a,x in zip(u,r)),r,t+(r,))
                return
            hi=min(cap[j],left)
            if i: hi=min(hi,l[i-1]-l[i]+sum(prev[:j])-s+left)
            for x in range(max(0,left-sum(cap[j+1:])),hi+1):
                yield from row(j+1,left-x,r+(x,))
        yield from row(0,s,())
    yield from rec(0,(0,)*k,(),())

class Corrections:
    def __init__(self,G,p,D):
        self.A=G.A
        self.par=G.A@p%D
        self.ids,self.gates,self.known,self.vectors=[],[],[],set()
        self.sol=Solver(name="g3")
        ds=[[x for x in range(-2*D,2*D+1) if (x+y)%D==0] for y in p]
        top=0
        for dd in ds:
            ids=list(range(top+1,top+len(dd)+1))
            top+=len(dd)
            self.ids.append(dict(zip(dd,ids)))
            self.sol.add_clause(ids)
            for a,b in combinations(ids,2): self.sol.add_clause([-a,-b])
        for i,a in enumerate(G.A):
            jj=np.flatnonzero(a)
            gates={}
            cc=list(map(int,a[jj]))
            for xs in product(*(ds[j] for j in jj)):
                need=-sum(c*x for c,x in zip(cc,xs))
                if need<=self.par[i]: continue
                if need not in gates:
                    top+=1
                    gates[need]=top
                    self.gates.append((i,need,top))
                self.sol.add_clause([-gates[need]]+[-self.ids[j][x] for j,x in zip(jj,xs)])
    def insert(self,v):
        t=tuple(map(int,v))
        if t in self.vectors: return
        self.vectors.add(t)
        self.known.append(np.maximum(self.par,-self.A@v))
        if all(x in m for m,x in zip(self.ids,t)):
            self.sol.add_clause([-m[x] for m,x in zip(self.ids,t)])
    def get(self,s,L,search):
        poss=[r for r in self.known if np.all(r<=s)]
        if len(poss)<4 and search:
            ass=[g for i,t,g in self.gates if s[i]<t]
            while len(poss)<4 and self.sol.solve(assumptions=ass):
                model=set(self.sol.get_model())
                v=np.array([next(x for x,k in m.items() if k in model) for m in self.ids])
                self.insert(v)
                r=self.known[-1]
                assert np.all(r<=s)
                poss.append(r)
        if len(poss)<4: return None
        r=L.copy()
        for _ in range(4):
            j=min(range(len(poss)),key=lambda i:(np.count_nonzero(poss[i]>r),np.maximum(poss[i]-r,0).sum()))
            r=np.maximum(r,poss.pop(j))
        return r

def exactlp(G,L,U):
    J=np.flatnonzero(U>=0)
    M=np.vstack((-G.R,G.R[J]))
    b=np.r_[-L,U[J]]
    assert max(abs(b))<10**6
    lp=linprog(G.R.sum(axis=0),A_ub=M,b_ub=b,bounds=(None,None),method="highs-ds")
    if lp.success:
        h,q=rational(lp.x)
        assert np.all(M@h<=q*b)
        return h,q
    assert lp.status==2
    dl=linprog(b,A_eq=np.vstack((M.T,np.ones(len(b)))),
               b_eq=np.r_[np.zeros(M.shape[1]),1],bounds=(0,None),method="highs-ds")
    assert dl.success
    y,q=rational(dl.x)
    assert min(y)>=0 and not np.any(M.T@y) and y@b<0
    return None

def hit(G,b,ts):
    h=G.hive(b[0],ts[0])
    sl=[G.R@G.hive(b[0],t) for t in ts]
    T=np.flatnonzero(np.max(sl,axis=0)==0)
    c=G.R[:,:G.B]@h[:G.B]
    while len(T):
        v=G.A[T].sum(axis=0)
        lp=linprog(-v,A_ub=-G.A,b_ub=c,bounds=(None,None),method="highs-ds")
        assert lp.success
        x,q=rational(lp.x)
        s=q*c+G.A@x
        assert min(s)>=0
        U=T[s[T]==0]
        if len(U)==len(T):
            y,q=rational(-lp.ineqlin.marginals)
            assert min(y)>=0 and np.array_equal(G.A.T@y,-q*v) and y@c+q*c[T].sum()==0
            break
        T=U
    dim=len(null(G.A[T],G.d))
    I=sum(all(x[i]>0 or i in T for i in range(len(x))) for x in sl)
    print("QUALIFYING",b,"tableaux",ts,"full dimension",dim,"I",I,flush=True)
    m=2
    while True:
        f=sum(1 for _ in tableaux(tuple(tuple(m*x for x in a) for a in b)))
        print("dilation",m,f,flush=True)
        if dim==2: assert f==6+I
        if dim<=2 or f>comb(m+2,2): break
        m+=1

class Search:
    def __init__(self,G,T,p,D):
        self.G,self.p,self.D=G,p,D
        self.delta=G.A@p%D
        self.T=T[self.delta[T]==0]
        A=S.Matrix(G.A[self.T].tolist())
        basis=list(A.T.rref()[1])
        assert len(basis)==G.d
        self.cuts={}
        def add(ids):
            z=tuple(sorted(map(int,ids)))
            assert z
            self.cuts[z]=np.array(z,np.int64)
        # Exact fundamental cocircuits force all coloops zero at the root.
        W=A*A[basis,:].inv()
        for j in range(W.cols):
            add(self.T[[i for i,x in enumerate(W[:,j]) if x]])
        for i in range(G.d):
            v=np.zeros(G.d,np.int64)
            v[i]=1
            add(self.T[(G.A[self.T]@v)!=0])
            for j in range(i):
                for a in (-1,1):
                    v[j]=a
                    add(self.T[(G.A[self.T]@v)!=0])
                v[j]=0
        self.clean()
        self.stack=[(self.delta.copy(),np.full(len(self.delta),-1,np.int64))]
        self.stats=Counter()
        self.co=None
    def clean(self):
        C=[]
        for k in sorted(self.cuts,key=len):
            s=frozenset(k)
            if not any(t<=s for t in C): C.append(s)
        self.C=[np.array(sorted(s),np.int64) for s in C]
    def complement(self,r,L,U):
        a=L.copy()
        for i in sorted(np.flatnonzero(r>L),key=lambda j:(U[j]<0,r[j]-L[j],j)):
            w=r[i]-self.D
            if U[i]>=0 and U[i]<=w:
                self.stack.append((a,U.copy()))
                return
            u=U.copy()
            u[i]=w
            self.stack.append((a.copy(),u))
            a[i]=r[i]
    def run(self,deadline):
        G,p,D,T,st=self.G,self.p,self.D,self.T,self.stats
        while self.stack and monotonic()<deadline:
            L,U=self.stack.pop()
            st["nodes"]+=1
            bad=False
            for C in self.C:
                if np.any(U[C]==0): continue
                choices=C[L[C]==0]
                if not len(choices):
                    bad=True
                    break
                if len(choices)==1: U[choices[0]]=0
            if bad:
                st["rank prune"]+=1
                continue
            if self.co is not None and self.co.get(L,L,False) is not None:
                st["four known"]+=1
                continue
            lp=exactlp(G,L,U)
            if lp is None:
                st["Farkas"]+=1
                continue
            h,q=lp
            sl=G.R@h
            floor=self.delta+D*((sl-q*self.delta)//(D*q))
            Z=T[sl[T]==0]
            N=null(G.A[Z],G.d)
            if N:
                for v in N:
                    C=tuple(map(int,T[(G.A[T]@v)%P!=0]))
                    assert C
                    self.cuts[C]=np.array(C,np.int64)
                self.clean()
                cand=[C for C in self.C if not np.any(sl[C]==0)]
                C=min(cand,key=lambda C:np.count_nonzero(L[C]==0))
                r=L.copy()
                r[C]=np.maximum(r[C],D)
                self.complement(r,L,U)
                st["rank split"]+=1
                continue
            if self.co is None: self.co=Corrections(G,p,D)
            req=self.co.get(floor,L,True)
            if req is not None:
                self.complement(req,L,U)
                st["four corrections"]+=1
                continue
            J=np.flatnonzero(sl!=q*floor)
            if len(J):
                i=min(J,key=lambda j:(floor[j]-L[j],j))
                u=U.copy()
                u[i]=floor[i]
                a=L.copy()
                a[i]=floor[i]+D
                self.stack.extend([(a,U.copy()),(L.copy(),u)])
                st["residue split"]+=1
                continue
            assert np.all(h%q==0)
            h=h//q
            assert not np.any(h[:G.B]%D) and np.array_equal(h[G.B:]%D,p)
            b=G.parts(h//D)
            ts=list(islice(tableaux(b),4))
            if len(ts)<4:
                assert len(ts)==3
                print("actual vertex",G.n,D,"numerators",h.tolist(),flush=True)
                hit(G,b,ts)
                raise SystemExit
            for t in ts:
                v=D*G.hive(b[0],t)-h
                assert not np.any(v[:G.B])
                self.co.insert(v[G.B:])
            req=self.co.get(G.R@h,L,False)
            assert req is not None
            self.complement(req,L,U)
            st["tableau split"]+=1
        if not self.stack and self.co is not None:
            self.co.sol.delete()
            self.co=None
        return not self.stack

l7=(9,8,8,3,3,2,0)
t7=((10,0,0,0),(2,2,0,0),(0,2,2,0),(5,5,1,1),(0,2,0,0),(1,0,3,0),(4,1,0,3))
done=Counter()
totals=Counter()
backlog=[]
for n,l,t in [(7,l7,t7),(8,tuple(x+2 for x in l7)+(0,),t7+((2,0,0,0),))]:
    G=Grid(n)
    h=G.hive(tuple(2*x for x in l),t)
    T=np.flatnonzero((G.R@h==0)&np.any(G.A!=0,axis=1))
    # Every full-size nonzero minor divides 24 (the preceding exact
    # enumeration gave 2,4,6,8); all residue classes occur modulo 24.
    K=residues(G.d,canon(G.A[T].tolist()),24)
    jobs=[]
    for w in K:
        g=gcd(24,*w)
        D=24//g
        if D>1: jobs.append((D,tuple(x//g for x in w)))
    jobs.sort(key=lambda t:(t[0]==2,t[0],t[1]))
    print("rank",n,"candidate residue inventory",dict(sorted(Counter(D for D,p in jobs).items())),flush=True)
    for D,p in jobs:
        if n==7 and D==2:
            done[n,D,"previous exhaustive run"]+=1
            continue
        if monotonic()>end-1:
            done[n,D,"not started"]+=1
            continue
        s=Search(G,T,np.array(p,np.int64),D)
        if s.run(min(end,monotonic()+3.5)):
            done[n,D,"excluded"]+=1
            totals.update(s.stats)
        else:
            backlog.append((n,D,p,s))
    print("first pass",n,dict(sorted(done.items())),"pending",len(backlog),
          "seconds",round(monotonic()-start,1),flush=True)

while backlog and monotonic()<end-1:
    n,D,p,s=backlog.pop(0)
    if s.run(min(end,monotonic()+6)):
        done[n,D,"excluded"]+=1
        totals.update(s.stats)
    else: backlog.append((n,D,p,s))
print("RESULT",dict(sorted(done.items())),"certificate nodes for completed searches",dict(totals),
      "pending by rank/order",dict(Counter((n,D) for n,D,p,s in backlog)),flush=True)
for n,D,p,s in backlog[:8]:
    print("pending",n,D,p,"remaining boxes",len(s.stack),"visited",s.stats["nodes"])
```
