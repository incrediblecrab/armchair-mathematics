```python
import time, random
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations
from fractions import Fraction as Q
from math import lcm
import numpy as np
from scipy.optimize import linprog
import sympy as sp

start = time.monotonic()
rng = random.Random(217853414)

# A profile is (skew row lengths, content, inner row gaps), with inner last part 0.
def boundary(p):
    w,m,g = p
    l = tuple(reversed(tuple(accumulate((0,)+g[::-1]))))
    return l,m,tuple(a+b for a,b in zip(l,w))

def tabs(p,limit):
    w,m,g = p
    n,k = len(w),len(m)
    zero = (0,)*k
    @lru_cache(None)
    def visit(i,u,prev):
        if i==n:
            return ((),) if u==m else ()
        rem = n-i-1
        # Interlacing with final content across the rem remaining rows.
        lo = [max(0,m[j+rem]-u[j]) if j+rem<k else 0 for j in range(k)]
        hi = [min(m[j]-u[j],u[j-1]-u[j]) if j else m[0]-u[0] for j in range(k)]
        if any(a>b for a,b in zip(lo,hi)):
            return ()
        L,H = [0]*(k+1),[0]*(k+1)
        for j in reversed(range(k)):
            L[j],H[j] = L[j+1]+lo[j],H[j+1]+hi[j]
        if not L[0]<=w[i]<=H[0]:
            return ()
        cap = [g[i-1]+s for s in (0,*accumulate(prev[:-1]))] if i else [w[i]]*k
        row,out = [0]*k,[]
        def fill(j,left):
            if j==k:
                r = tuple(row)
                for tail in visit(i+1,tuple(a+b for a,b in zip(u,r)),r):
                    out.append((r,)+tail)
                    if len(out)==limit:
                        break
                return
            low = max(lo[j],left-H[j+1])
            high = min(hi[j],left-L[j+1],cap[j]-w[i]+left)
            for x in range(low,high+1):
                row[j]=x
                fill(j+1,left-x)
                if len(out)==limit:
                    break
        fill(0,w[i])
        return tuple(out)
    out = visit(0,zero,zero)
    visit.cache_clear()
    return out

def colforms(X):
    P = X.cumsum(axis=-1)
    return P[...,1:,:]-np.pad(P[...,:-1,:-1],[(0,0)]*(P.ndim-1)+[(1,0)])

def planted(n):
    a = rng.randint(3,n)
    k = rng.randint(2,min(a,7))
    cols = [k]+[rng.randint(1,k) for _ in range(rng.randint(1,5))]
    m = tuple(sum(h>j for h in cols) for j in range(k))
    curr = m
    X = np.zeros((n,k),dtype=int)
    sites = sorted(rng.sample(range(n),a))
    for t in reversed(range(a)):
        old = tuple(rng.randint(curr[j+1] if j+1<k else 0,curr[j]) if j<t else 0
                    for j in range(k))
        X[sites[t]] = np.subtract(curr,old)
        curr = old
    assert not any(curr)
    w = tuple(map(int,X.sum(axis=1)))
    h = colforms(X).max(axis=-1)
    loosen = rng.choice((0.08,0.3,0.65,1.0))
    g = tuple(min(w[i+1],max(int(h[i]),0,w[i+1]-w[i])+int(rng.random()<loosen))
              for i in range(n-1))
    return w,m,g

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
    B = B.copy()%1009
    r = 0
    for j in range(B.shape[1]):
        hits = np.flatnonzero(B[r:,j])
        if len(hits):
            i = r+int(hits[0])
            B[[r,i]]=B[[i,r]]
            z = B[r]*pow(int(B[r,j]),-1,1009)%1009
            B[r+1:] = (B[r+1:]-B[r+1:,j,None]*z)%1009
            r += 1
            if r==len(B):
                break
    return r

def exactvec(x):
    v = [Q(float(a)).limit_denominator(10**6) for a in x]
    d = lcm(*(a.denominator for a in v))
    return d,np.array([int(a*d) for a in v],dtype=object)

def hulltest(p,X):
    # Three points in triangle order, or four points in 00,01,10,11 order.
    w,m,g = p
    I,J,F,A,idx = system(len(w),len(m))
    S = X[:,I,J]
    b = np.array([0 if i<0 else g[i] for i in idx])
    s = b[:,None]-A@S.T
    assert (s>=0).all() and (F@S.T==np.array(w+m)[:,None]).all()
    u,v = S[1]-S[0],S[2]-S[0]
    a = int(np.flatnonzero(u)[0])
    c = int(np.flatnonzero(u[a]*v-v[a]*u)[0])
    det = int(u[a]*v[c]-v[a]*u[c])
    faces = [(0,1,2),(1,2,0),(2,0,1)] if len(S)==3 else [(0,1,2),(1,3,0),(3,2,1),(2,0,3)]
    def outside(center,k,D):
        D = np.array(D,dtype=object)
        left,rate = k*b-A@center,A@D
        assert min(left)>=0 and not any(F@D)
        t = min([Q(1)]+[Q(int(x),int(y)) for x,y in zip(left,rate) if y>0])/2
        assert t>0
        z = [(Q(int(x))+t*int(y))/k for x,y in zip(center,D)]
        q = lcm(*(x.denominator for x in z))
        W = np.array([int(x*q) for x in z],dtype=object)
        assert (A@W<=q*b).all() and (F@W==q*np.array(w+m)).all()
        y = W-q*S[0]
        alpha = Q(int(y[a]*v[c]-y[c]*v[a]),det)
        beta = Q(int(u[a]*y[c]-u[c]*y[a]),det)
        off = next((h for h in range(len(u)) if y[h]!=alpha*u[h]+beta*v[h]),None)
        assert off is not None or min(alpha,beta)<0 or (alpha+beta>q if len(S)==3 else max(alpha,beta)>q)
        return False,dict(q=q,scaled_rows=[(int(i+1),int(j+1),int(x)) for i,j,x in zip(I,J,W) if x],
                          pivots=(a,c),off_plane_coordinate=off,scaled_ab=(str(alpha),str(beta)))
    for i,j,k in faces:
        if not np.any((s[:,i]==0)&(s[:,j]==0)&(s[:,k]>0)):
            return outside(S[i]+S[j],2,S[i]+S[j]-2*S[k])
    T = A[np.all(s==0,axis=1)&np.any(A!=0,axis=1)]
    z = linprog(T.sum(axis=0),A_ub=T,b_ub=np.zeros(len(T)),A_eq=F,b_eq=np.zeros(len(F)),
                bounds=(-1,1),method="highs")
    assert z.success,z.message
    _,D = exactvec(z.x)
    assert not any(F@D) and (T@D<=0).all()
    if any(T@D):
        return outside(S.sum(axis=0),len(S),D)
    den,Y = exactvec(np.r_[z.ineqlin.marginals,z.eqlin.marginals])
    pos = den-Y[:len(T)]
    assert min(pos)>0 and (T.T@pos==F.T@Y[len(T):]).all()
    L = np.vstack((F,T))
    rank = modrank(L)
    if rank<len(u)-2:
        K = sp.Matrix(L.tolist()).nullspace()
        for v0 in K:
            d = lcm(*(int(x.q) for x in v0))
            D = np.array([int(d*x) for x in v0],dtype=object)
            if any(det*D-(D[a]*v[c]-D[c]*v[a])*u-(u[a]*D[c]-u[c]*D[a])*v):
                return outside(S.sum(axis=0),len(S),D)
        assert len(K)==2
    return True,(len(u),len(T),len(u)-2)

# Two independent coefficient-two arrays guarantee all four sums in the parent.
# Screen their column forms *before* spending time enumerating the parent.
N = 208
cats = {8:[],9:[]}
known = {n:set() for n in cats}
attempts = Counter()
for ix in range(N):
    for n,C in cats.items():
        while True:
            attempts[n]+=1
            p = planted(n)
            if p in known[n]:
                continue
            known[n].add(p)
            arr = tabs(p,3)
            if len(arr)!=2:
                continue
            w,m,g = p
            X = np.pad(np.array(arr),((0,0),(0,0),(0,n-len(m))))
            d = X[1]-X[0]
            key = tuple((d if d.flat[np.flatnonzero(d)[0]]>0 else -d).ravel())
            C.append((p,X,colforms(X),key))
            break
print("catalogs", {n:len(c) for n,c in cats.items()}, "draws",dict(attempts),flush=True)

order = list(combinations(range(N),2))
rng.shuffle(order)
stats = {n:Counter() for n in cats}
seen = {n:{} for n in cats}
seen_cuts = {}
first = set()
def rows(X):
    return ["/".join(".".join(str(j+1) for j,x in enumerate(r) for _ in range(int(x))) or "-"
                     for r in t) for t in X]

for pairno,(i,j) in enumerate(order):
    if time.monotonic()-start>242:
        print("budget stop before pair",pairno,(i,j),flush=True)
        break
    for n,C in cats.items():
        st = stats[n]
        st["pairs"]+=1
        (p,X,H,u),(q,Y,K,v) = C[i],C[j]
        if u==v:
            st["parallel"]+=1
            continue
        ht = (H[:,None]+K[None,:]).max(axis=-1).reshape(4,n-1)
        w = tuple(a+b for a,b in zip(p[0],q[0]))
        if not np.any((ht==ht.max(axis=0)).sum(axis=0)==1):
            continue
        g = tuple(a+b for a,b in zip(p[2],q[2]))
        cuts = []
        for r in range(n-1):
            e = int(ht[:,r].argmax())
            h = int(ht[e,r])-1
            if h>=max(0,w[r+1]-w[r]) and all(ht[t,r]<=h for t in range(4) if t!=e):
                cuts.append((r,e,h))
        if not cuts:
            continue
        st["pairs with admissible cut"]+=1
        k = max(len(p[1]),len(q[1]))
        m = tuple((p[1]+(0,)*n)[h]+(q[1]+(0,)*n)[h] for h in range(k))
        parent = (w,m,g)
        if parent not in seen[n]:
            arr = tabs(parent,5)
            if len(arr)<4:
                raise AssertionError((p,q,parent))
            seen[n][parent] = len(arr)
        if seen[n][parent]!=4:
            continue
        st["qualified four-tableau pairs"]+=1
        S = (X[:,None]+Y[None,:]).reshape(4,n,n)[:,:,:k]
        if isinstance(seen[n][parent],int):
            same,cert = hulltest(parent,S)
            seen[n][parent] = ("parallelogram" if same else "enlarged",cert)
        typ = seen[n][parent][0]
        for r,e,h in cuts:
            cut = (w,m,g[:r]+(h,)+g[r+1:])
            surv = np.delete(S,e,axis=0)
            if cut not in seen_cuts:
                actual = tabs(cut,4)
                assert {tuple(map(tuple,t)) for t in surv}==set(actual) and len(actual)==3
                same,cert = hulltest(cut,surv)
                seen_cuts[cut] = same,cert
                st["distinct tested cuts"]+=1
                B = boundary(cut)
                spread = [x[0]-(x[-1] if len(x)==n else 0) for x in B]
                if min(spread)>=3 and max(spread)>=6:
                    st["distinct cuts all spreads >=3, max >=6"]+=1
            same,cert = seen_cuts[cut]
            st["triangle from "+typ if same else "OUTSIDE"]+=1
            if (n,typ) not in first or not same:
                print("case",n,typ,"summands",boundary(p),boundary(q),
                      "interface",r+1,"gap",g[r],"->",h,"discard",e,
                      "cut",boundary(cut),"survivors",rows(surv),"exact hull result",(same,cert),
                      flush=True)
                first.add((n,typ))
            if not same:
                D = cert["q"]
                print("COUNTEREXAMPLE H(1)=3; H(%d)>=%d"%(D,(D+1)*(D+2)//2+1),flush=True)
                raise SystemExit
print("totals", {n:dict(st) for n,st in stats.items()})
print("distinct cuttable parents", {n:dict(Counter(v if isinstance(v,int) else v[0] for v in z.values()))
                                      for n,z in seen.items()}, "distinct triangles",len(seen_cuts))
```
