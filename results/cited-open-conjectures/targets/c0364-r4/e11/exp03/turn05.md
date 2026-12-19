```python
from itertools import accumulate, permutations, zip_longest
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

begin = time.monotonic()
class Stop(Exception): pass
def clock():
    if time.monotonic()-begin > 244: raise Stop

def conj(p):
    return tuple(sum(a>=j for a in p) for j in range(1,max(p,default=0)+1))
def trans(B): return tuple(map(conj,B))
def add(p,q): return tuple(a+b for a,b in zip_longest(p,q,fillvalue=0))
def orientations(B):
    n=len(B[2])
    def norm(p):
        p=p+(0,)*(n-len(p))
        return tuple(v-p[-1] for v in p)
    def dual(p): return tuple(p[0]-v for v in p[::-1])
    a,b,c=map(norm,B)
    for x,y,z in permutations((a,b,dual(c))):
        v=dual(z)
        t,rem=divmod(sum(x)+sum(y)-sum(v),n)
        assert not rem and t>=0
        yield x,y,tuple(a+t for a in v)

@lru_cache(None)
def system(n):
    ij=[(i,j) for i in range(n) for j in range(i+1)]
    I,J=np.array(ij).T
    F=np.array([I==i for i in range(n)]+[J==j for j in range(n)],dtype=int)
    A=[]; ids={}
    def row(key,v):
        A.append(v)
        ids[key]=len(A)
    for h,(i,j) in enumerate(ij):
        row(('x',i,j),-np.eye(len(ij),dtype=int)[h])
    for i in range(n):
        for j in range(1,n):
            row(('w',i,j),((I<=i)&(J==j)).astype(int)-((I<i)&(J==j-1)))
    for i in range(n-1):
        for j in range(n):
            row(('c',i,j),((I==i+1)&(J<=j)).astype(int)-((I==i)&(J<j)))
    return ij,I,J,F,np.array(A),ids

# Enumerate in a unit relaxation of the *parent* inequalities. Negative entries
# are offsets paid for by a positive translated cell; all arithmetic is integral.
def enumerate_rows(w,m,g,Xlo,word,col,limit,anchor=None,budget=150000):
    n=len(w)
    suffix=np.zeros((n+1,n),dtype=int)
    for i in reversed(range(n)): suffix[i]=suffix[i+1]+Xlo[i]
    nodes=0
    class Limit(Exception): pass
    @lru_cache(None)
    def rec(i,u,prev):
        nonlocal nodes
        nodes+=1
        if nodes%512==0: clock()
        if nodes>budget: raise Limit
        if i==n: return ((),) if tuple(m)==u else ()
        low=list(map(int,Xlo[i]))
        high=[int(m[j]-u[j]-suffix[i+1,j]) for j in range(n)]
        for j in range(1,n):
            high[j]=min(high[j],u[j-1]-u[j]+int(word[i,j]))
        for j in range(i+1,n): low[j]=high[j]=0
        if anchor is not None:
            for j in range(i+1):
                low[j]=max(low[j],int(anchor[i,j])-1)
                high[j]=min(high[j],int(anchor[i,j])+1)
        if any(a>b for a,b in zip(low,high)): return ()
        L,H=[0]*(n+1),[0]*(n+1)
        for j in reversed(range(n)): L[j],H[j]=L[j+1]+low[j],H[j+1]+high[j]
        if not L[0]<=w[i]<=H[0]: return ()
        cap=[int(g[i-1]+s+col[i-1,j]) for j,s in enumerate((0,*accumulate(prev[:-1])))] if i else None
        row=[0]*n
        out=[]
        def fill(j,left):
            if j==n:
                r=tuple(row)
                for tail in rec(i+1,tuple(a+b for a,b in zip(u,r)),r):
                    out.append((r,)+tail)
                    if len(out)==limit: break
                return
            hi=min(high[j],left-L[j+1])
            if cap is not None: hi=min(hi,cap[j]-w[i]+left)
            rg=range(max(low[j],left-H[j+1]),hi+1)
            if anchor is not None and len(rg)>1:
                rg=sorted(rg,key=lambda x:abs(x-int(anchor[i,j])))
            for v in rg:
                row[j]=v; fill(j+1,left-v)
                if len(out)==limit: break
        fill(0,w[i])
        return tuple(out)
    try: result=rec(0,(0,)*n,(0,)*n)
    except Limit: result=None
    rec.cache_clear()
    return result

def rankmod(L):
    L=L.copy()%1009
    r=0
    for j in range(L.shape[1]):
        hits=np.flatnonzero(L[r:,j])
        if len(hits):
            i=r+int(hits[0]); L[[r,i]]=L[[i,r]]
            z=L[r]*pow(int(L[r,j]),-1,1009)%1009
            L[r+1:]=(L[r+1:]-L[r+1:,j,None]*z)%1009
            r+=1
            if r==len(L): break
    return r
planes=set()
def triangle(n,F,A,kept,b,S):
    B=A[kept]; s=b[kept,None]-B@S.T
    if np.any(s<0): return "survivors impossible"
    for i in range(3):
        h,j=(i+1)%3,(i+2)%3
        if not np.any((s[:,h]==0)&(s[:,j]==0)&(s[:,i]>0)): return None
    ids=np.flatnonzero(kept)[(s==0).all(axis=1)&(B!=0).any(axis=1)]
    key=n,tuple(ids)
    if key in planes: return "triangle"
    T=A[ids]
    if rankmod(np.vstack((T,F)))!=A.shape[1]-2: return None
    res=linprog(T.sum(axis=0),A_ub=T,b_ub=np.zeros(len(T)),A_eq=F,b_eq=np.zeros(len(F)),
                bounds=(-1,1),method="highs")
    assert res.success
    if res.fun < -1e-6: return None
    y=[Fraction(float(x)).limit_denominator(10**5) for x in
       np.r_[res.ineqlin.marginals,res.eqlin.marginals]]
    d=lcm(*(x.denominator for x in y))
    Y=np.array([int(x*d) for x in y],dtype=object)
    pos=d-Y[:len(T)]
    if not ((pos>0).all() and (T.T@pos==F.T@Y[len(T):]).all()): return None
    planes.add(key)
    return "triangle"

def audit(name,B):
    l,m,v=B; n=len(v); w=tuple(b-a for a,b in zip(l,v)); g=tuple(a-b for a,b in zip(l,l[1:]))
    ij,I,J,F,A,ids=system(n)
    Z=np.zeros((n,n),dtype=int)
    X=np.array(enumerate_rows(w,m,g,Z,Z,Z,5))
    assert len(X)==4
    S=X[:,I,J]
    b=np.zeros(len(A),dtype=int)
    for (typ,i,j),h in ids.items():
        if typ=='c': b[h-1]=g[i]
    AS=A@S.T
    assert (AS<=b[:,None]).all()
    clauses=[]
    # Boolean h means the integer slack of the *added tableau*, not the
    # translated parent, is positive. Both sides of a nonnegative sum
    # identity have nonempty support together.
    def eqsupport(left,right):
        left=[h for h in left if h]; right=[h for h in right if h]
        for a in left: clauses.append([-a]+right)
        for a in right: clauses.append([-a]+left)
    def h(t,i,j): return ids.get((t,i,j),0)
    for i in range(n-1):
        for j in range(n-1):
            eqsupport([h('c',i,j),h('x',i,j)],
                      [h('c',i,j+1),h('x',i+1,j+1)])
    for j in range(1,n):
        eqsupport([h('w',0,j),h('x',0,j)],[])
        for i in range(n-1):
            eqsupport([h('w',i,j),h('x',i,j-1)],
                      [h('w',i+1,j),h('x',i+1,j)])
    known=set(map(tuple,S))
    blocks=set()
    def blocker(D):
        if tuple(D) in known: return None
        dem=A@D-b
        if dem.max()>1: return None
        z=tuple(int(i+1) for i in np.flatnonzero(dem>0))
        assert z and (F@D==F@S[0]).all()
        return z
    # Preload nearby fifth-parent obstructions, each reproducible from a
    # two-row/two-letter exchange or a sum/difference of the four tableaux.
    for a in S:
        for x in S:
            for y in S:
                z=blocker(a+x-y)
                if z: blocks.add(z)
        for i in range(n):
            for k in range(i+1,n):
                for j in range(i+1):
                    for t in range(j+1,i+1):
                        D=np.zeros_like(Z)
                        D[i,j]=D[k,t]=1; D[i,t]=D[k,j]=-1
                        for sg in (-1,1):
                            z=blocker(a+sg*D[I,J])
                            if z: blocks.add(z)
    stats=Counter()
    for r in range(n-1):
        rr=np.array([h('c',r,j)-1 for j in range(n)])
        for j,row in enumerate(rr):
            e=int(AS[row].argmax()); keptE=[a for a in range(4) if a!=e]
            R=S[keptE]; u,vv=R[1]-R[0],R[2]-R[0]
            a=int(np.flatnonzero(u)[0])
            if not np.any(u[a]*vv!=vv[a]*u): continue
            cut=int(AS[row,e])-1
            req=AS[rr][:,keptE].max(axis=1)-cut
            if req[j]>0: continue
            clock()
            st=Counter()
            with Solver(name='g3',bootstrap_with=clauses) as sol:
                for z in blocks: sol.add_clause([-i for i in z])
                # If c_l-c_j >= req_l>0, both c_l and at least one
                # positive cell on the enhancing side of the prefix
                # difference are mandatory in the translating tableau.
                for t in np.flatnonzero(req>0):
                    sol.add_clause([int(rr[t]+1)])
                    opts=([h('x',r+1,k) for k in range(t+1,j+1)] if t<j else
                          [h('x',r,k) for k in range(j,t)])
                    sol.add_clause([p for p in opts if p])
                it=0
                while sol.solve():
                    clock(); it+=1
                    if it>120:
                        st["iteration limit"]=1; break
                    positive={i for i in sol.get_model() if 0<i<=len(A)}
                    # Grow to a maximal allowed support. A triangle envelope there
                    # certifies every smaller support, independent of multiplicities.
                    for z in range(1,len(A)+1):
                        if z not in positive and sol.solve(assumptions=[*positive,z]):
                            positive.update(i for i in sol.get_model() if 0<i<=len(A))
                    mask=np.array([i+1 in positive for i in range(len(A))])
                    rhs=b.copy(); keep=~mask
                    for t,k in enumerate(rr):
                        if not mask[k] or t==j:
                            keep[k]=True
                            rhs[k]=min(rhs[k],cut) if not mask[k] else cut
                    ans=triangle(n,F,A,keep,rhs,R)
                    if ans is not None:
                        st[ans]+=1
                    else:
                        lower=Z.copy(); word=Z.copy(); col=Z.copy()
                        for (typ,i,k),idx in ids.items():
                            if mask[idx-1]:
                                if typ=='x': lower[i,k]=-1
                                elif typ=='c': col[i,k]=1
                                else: word[i,k]=1
                        extra=None
                        for anchor in (X[e],X[keptE[0]]):
                            arr=enumerate_rows(w,m,g,lower,word,col,5,anchor,3500)
                            if arr is not None:
                                for x in arr:
                                    D=np.array(x)[I,J]
                                    if tuple(D) not in known:
                                        extra=blocker(D)
                                        assert extra and set(extra)<=positive
                                        break
                            if extra: break
                        if extra:
                            blocks.add(extra); sol.add_clause([-i for i in extra])
                            st["new verified fifth blockers"]+=1
                            continue
                        # Do not call this support or any subset of it excluded.
                        st["unresolved envelopes"]+=1
                    sol.add_clause([int(i+1) for i in np.flatnonzero(~mask)])
                else:
                    if not st["unresolved envelopes"]: st["universally excluded"]=1
            stats.update(st); stats["separating letter tests"]+=1
            print(name,"interface",r+1,"letter",j+1,"discard",e,dict(st),flush=True)
    print("DONE",name,dict(stats),"verified distinct blockers",len(blocks),flush=True)

near=((7,5,4,3,3,3,1,0),(6,6,5,2,2),(12,10,5,5,5,5,3,2))
base=((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3))
other=tuple(add(a,b) for a,b in zip(base,trans(((6,1),(5,2),(8,5,1)))))
try:
    for label,B in (("near'",trans(near)),("near",near),("other'",trans(other)),("other",other)):
        for t,D in enumerate(orientations(B)):
            clock(); audit(label+":"+str(t),D)
except Stop:
    print("budget; only individually completed separating-letter tests count",flush=True)
print("exact plane masks",len(planes))
```
