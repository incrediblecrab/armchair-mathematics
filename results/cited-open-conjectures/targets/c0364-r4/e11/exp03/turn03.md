```python
from itertools import accumulate, permutations, zip_longest
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
from scipy.optimize import linprog
import sympy as sp

start = time.monotonic()
class Budget(Exception): pass
def clock():
    if time.monotonic()-start > 247:
        raise Budget

def conj(p):
    return tuple(sum(a>=j for a in p) for j in range(1,max(p,default=0)+1))
def trans(B): return tuple(map(conj,B))
def add(p,q): return tuple(a+b for a,b in zip_longest(p,q,fillvalue=0))
def pad(p,n): return p+(0,)*(n-len(p))
def trim(p): return tuple(x for x in p if x)
def profile(B):
    a,m,b = B
    a = pad(a,len(b))
    return tuple(y-x for x,y in zip(a,b)),trim(m),tuple(x-y for x,y in zip(a,a[1:]))
def boundary(w,m,g):
    a = tuple(accumulate((0,)+g[::-1]))[::-1]
    return a,m,add(a,w)

def tabs(w,m,g,limit):
    k,n = len(m),len(w)
    zero = (0,)*k
    count = 0
    @lru_cache(None)
    def rec(i,u,prev):
        nonlocal count
        count += 1
        if not count%4096: clock()
        if i==n: return ((),) if u==m else ()
        rem = n-i-1
        lo = [max(0,m[j+rem]-u[j]) if j+rem<k else 0 for j in range(k)]
        hi = [min(m[j]-u[j],u[j-1]-u[j]) if j else m[0]-u[0] for j in range(k)]
        if any(a>b for a,b in zip(lo,hi)): return ()
        L,H = [0]*(k+1),[0]*(k+1)
        for j in reversed(range(k)):
            L[j],H[j] = L[j+1]+lo[j],H[j+1]+hi[j]
        if not L[0]<=w[i]<=H[0]: return ()
        cap = [g[i-1]+z for z in (0,*accumulate(prev[:-1]))] if i else [w[i]]*k
        row,out = [0]*k,[]
        def fill(j,left):
            if j==k:
                assert left==0
                r=tuple(row)
                for tail in rec(i+1,tuple(a+b for a,b in zip(u,r)),r):
                    out.append((r,)+tail)
                    if len(out)==limit: break
                return
            for z in range(max(lo[j],left-H[j+1]),min(hi[j],left-L[j+1],cap[j]-w[i]+left)+1):
                row[j]=z
                fill(j+1,left-z)
                if len(out)==limit: break
        fill(0,w[i])
        return tuple(out)
    ans=rec(0,zero,zero)
    rec.cache_clear()
    return ans

def forms(X):
    P = X.cumsum(axis=-1)
    return P[...,1:,:]-np.pad(P[...,:-1,:-1],[(0,0)]*(P.ndim-1)+[(1,0)])

@lru_cache(None)
def system(n,k):
    ij = [(i,j) for i in range(n) for j in range(min(k,i+1))]
    I,J = np.array(ij).T
    F = np.array([I==i for i in range(n)]+[J==j for j in range(k)],dtype=int)
    A = list(-np.eye(len(ij),dtype=int))
    idx = [-1]*len(A)
    for i in range(n):
        for j in range(1,k):
            A.append(((I<=i)&(J==j)).astype(int)-((I<i)&(J==j-1)))
            idx.append(-1)
    for i in range(n-1):
        for j in range(k):
            A.append(((I==i+1)&(J<=j)).astype(int)-((I==i)&(J<j)))
            idx.append(i)
    return I,J,F,np.array(A),idx

def modrank(B):
    B=B.copy()%1009
    r=0
    for j in range(B.shape[1]):
        hits=np.flatnonzero(B[r:,j])
        if len(hits):
            i=r+int(hits[0])
            B[[r,i]]=B[[i,r]]
            z=B[r]*pow(int(B[r,j]),-1,1009)%1009
            B[r+1:]=(B[r+1:]-B[r+1:,j,None]*z)%1009
            r+=1
            if r==len(B): break
    return r
def rational(x):
    v=[Fraction(float(a)).limit_denominator(10**6) for a in x]
    d=lcm(*(a.denominator for a in v))
    return d,np.array([int(a*d) for a in v],dtype=object)

planes = set()
def test(w,m,g,X):
    I,J,F,A,idx=system(len(w),len(m))
    S=X[:,I,J]
    b=np.array([0 if i<0 else g[i] for i in idx])
    s=b[:,None]-A@S.T
    assert min(s.ravel())>=0 and (F@S.T==np.array(w+m)[:,None]).all()
    u,v=S[1]-S[0],S[2]-S[0]
    a=int(np.flatnonzero(u)[0])
    cs=np.flatnonzero(u[a]*v-v[a]*u)
    if not len(cs): return "collinear"
    c=int(cs[0])
    det=int(u[a]*v[c]-u[c]*v[a])
    def escape(C,k,D):
        D=np.array(D,dtype=object)
        left,rate=k*b-A@C,A@D
        assert min(left)>=0 and not any(F@D)
        t=min([Fraction(1)]+[Fraction(int(x),int(y)) for x,y in zip(left,rate) if y>0])/2
        assert t>0
        z=[(int(x)+t*int(y))/k for x,y in zip(C,D)]
        q=lcm(*(x.denominator for x in z))
        W=np.array([int(q*x) for x in z],dtype=object)
        assert (A@W<=q*b).all() and (F@W==q*np.array(w+m)).all()
        y=W-q*S[0]
        alpha=Fraction(int(y[a]*v[c]-y[c]*v[a]),det)
        beta=Fraction(int(u[a]*y[c]-u[c]*y[a]),det)
        off=next((i for i in range(len(u)) if y[i]!=alpha*u[i]+beta*v[i]),None)
        assert off is not None or min(alpha,beta)<0 or alpha+beta>q
        assert len(tabs(w,m,g,4))==3
        print("COUNTEREXAMPLE",boundary(w,m,g),"base",X.tolist(),"den",q,
              "scaled",[(int(i+1),int(j+1),int(x)) for i,j,x in zip(I,J,W) if x],
              "separator",a,c,off,str(alpha),str(beta),flush=True)
        raise SystemExit
    for i in range(3):
        h,j=(i+1)%3,(i+2)%3
        if not np.any((s[:,h]==0)&(s[:,j]==0)&(s[:,i]>0)):
            return escape(S[h]+S[j],2,S[h]+S[j]-2*S[i])
    tight=(s==0).all(axis=1)&(A!=0).any(axis=1)
    key=(len(w),len(m),np.packbits(tight).tobytes())
    if key in planes: return "triangle"
    T=A[tight]
    sol=linprog(T.sum(axis=0),A_ub=T,b_ub=np.zeros(len(T)),A_eq=F,b_eq=np.zeros(len(F)),
                bounds=(-1,1),method="highs")
    assert sol.success
    _,D=rational(sol.x)
    assert not any(F@D) and (T@D<=0).all()
    if any(T@D): return escape(S.sum(axis=0),3,D)
    den,Y=rational(np.r_[sol.ineqlin.marginals,sol.eqlin.marginals])
    pos=den-Y[:len(T)]
    assert min(pos)>0 and (T.T@pos==F.T@Y[len(T):]).all()
    L=np.vstack((F,T))
    if modrank(L)<len(u)-2:
        K=sp.Matrix(L.tolist()).nullspace()
        for d in K:
            q=lcm(*(int(x.q) for x in d))
            D=np.array([int(q*x) for x in d],dtype=object)
            if any(det*D-(D[a]*v[c]-D[c]*v[a])*u-(u[a]*D[c]-u[c]*D[a])*v):
                return escape(S.sum(axis=0),3,D)
        assert len(K)==2
    planes.add(key)
    return "triangle"

def orientations(B):
    n=len(B[2])
    def norm(x):
        x=pad(x,n)
        return tuple(a-x[-1] for a in x)
    def dual(x): return tuple(x[0]-a for a in x[::-1])
    a,b,c=map(norm,B)
    for p,q,z in permutations((a,b,dual(c))):
        d=dual(z)
        t,rem=divmod(sum(p)+sum(q)-sum(d),n)
        assert rem==0 and t>=0
        yield trim(p),trim(q),tuple(x+t for x in d)

near=((7,5,4,3,3,3,1,0),(6,6,5,2,2),(12,10,5,5,5,5,3,2))
base=((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3))
other=tuple(add(a,b) for a,b in zip(base,trans(((6,1),(5,2),(8,5,1)))))
families=[]
seen=set()
for name,B in (("near'",trans(near)),("near",near),("other'",trans(other)),("other",other)):
    for i,D in enumerate(orientations(B)):
        if D not in seen:
            seen.add(D)
            families.append((name+":"+str(i),D))

prepared=[]
for name,B in families:
    w,m,g=profile(B)
    S=np.array(tabs(w,m,g,5))
    assert len(S)==4
    n=len(w)
    S=np.pad(S,((0,0),(0,0),(0,n-len(m))))
    A=forms(S)
    unique=(A==A.max(axis=0)).sum(axis=0)==1
    pairs=set()
    for r,j in zip(*np.nonzero(unique)):
        e=int(A[:,r,j].argmax())
        U=np.delete(S,e,axis=0).reshape(3,-1)
        u,v=U[1]-U[0],U[2]-U[0]
        a=int(np.flatnonzero(u)[0])
        if any(u[a]*v!=v[a]*u):
            pairs.add((int(r),e))
    print("primitive screen",name,"n",n,"unique noncollinear (interface,discard)",
          [(r+1,e) for r,e in sorted(pairs)],flush=True)
    if pairs: prepared.append((name,w,m,g,S,A,sorted(pairs)))

def search(entry):
    name,w,m,g,S,A,pairs=entry
    n=len(w)
    stats=Counter()
    first=None
    # Pieri content (1^h): one letter in each selected row, in successive order.
    # All extra inner shapes giving this strip are arbitrary expansions of its minimum gaps.
    for mask in range(1<<n):
        clock()
        stats["strip patterns"]+=1
        R=tuple((mask>>i)&1 for i in range(n))
        G=np.zeros((n,n),dtype=int)
        j=0
        for i,z in enumerate(R):
            if z:
                G[i,j]=1
                j+=1
        W=tuple(x+z for x,z in zip(w,R))
        M=trim(tuple(z+int(i<j) for i,z in enumerate(pad(m,n))))
        mn=tuple(min(W[i+1],g[i]+max(0,R[i+1]-R[i])) for i in range(n-1))
        heights=(A+forms(G)).max(axis=-1)
        for r,e in pairs:
            h=int(heights[e,r])-1
            if h<max(0,W[r+1]-W[r]) or any(heights[t,r]>h for t in range(4) if t!=e):
                continue
            stats["admissible strip cuts"]+=1
            X=np.delete(S+G,e,axis=0)[:,:,:len(M)]
            low=mn[:r]+(h,)+mn[r+1:]
            actual=tabs(W,M,low,4)
            if len(actual)==4:
                stats["fourth already at minimum"]+=1
                continue
            assert set(actual)=={tuple(map(tuple,x)) for x in X}
            stats["three at minimum"]+=1
            high=W[1:r+1]+(h,)+W[r+2:]
            known={tuple(map(tuple,x)) for x in X}
            closed=[]
            visited=set()
            def box(upper):
                nonlocal first
                if upper in visited or any(all(a<=b for a,b in zip(upper,V)) for V in closed):
                    return
                visited.add(upper)
                clock()
                arr=tabs(W,M,upper,4) if upper!=low else actual
                extras=[x for x in arr if x not in known]
                if not extras:
                    assert len(arr)==3
                    status=test(W,M,upper,X)
                    assert status=="triangle"
                    stats["certified upper boxes"]+=1
                    closed.append(upper)
                    if first is None:
                        first=(mask,r+1,e,boundary(W,M,upper))
                    return
                options=[]
                for x in extras:
                    hh=forms(np.array(x)).max(axis=-1)
                    options.append([(i,int(z)-1) for i,z in enumerate(hh) if z>low[i]])
                # Any admissible sub-box must kill this fourth tableau at some interface.
                for i,z in min(options,key=len):
                    assert low[i]<=z<upper[i]
                    box(upper[:i]+(z,)+upper[i+1:])
            box(high)
            stats["branch nodes"]+=len(visited)
        if mask and mask%1024==0:
            print("progress",name,mask,dict(stats),flush=True)
    print("CLOSED",name,dict(stats),"first maximal test",first,flush=True)

try:
    for entry in prepared: search(entry)
except Budget:
    print("time limit: only CLOSED families above are exhaustive; certified plane types",len(planes),flush=True)
else:
    print("all families finished; distinct certified plane types",len(planes),flush=True)
```
