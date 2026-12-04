```python
from math import comb, gcd
from collections import Counter
import numpy as np
from scipy.optimize import linprog
import time

# Couple the two signed folds of the same pair. Their shell profiles
# sum pointwise to a profile depending on i but NOT on its partner j.
# Also impose the sum over all j of the positive fold, for each fixed i.
start = time.monotonic()
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def col(n,j,N):
    return np.array([C(n,k-j) for k in range(N+1)],dtype=np.int64)
def family(n):
    F=[col(n-8,j,n) for j in range(9)]
    return (35*F[4]+56*F[5]+28*F[6]+8*F[7]+F[8],
            np.array([F[j]-F[8-j] for j in range(4)]))
def endpoints(p,d,l,u):
    # Vectorized over possible second-shell counts; p is an array of rows.
    lo=np.full(len(p),-10**7,dtype=np.int64)
    hi=-lo
    for j,c in enumerate(d):
        if c>0:
            lo=np.maximum(lo,-((p[:,j]-l[j])//c))
            hi=np.minimum(hi,(u[j]-p[:,j])//c)
        elif c<0:
            lo=np.maximum(lo,-((u[j]-p[:,j])//(-c)))
            hi=np.minimum(hi,(p[:,j]-l[j])//(-c))
        else:
            hi=np.where((p[:,j]<l[j])|(p[:,j]>u[j]),-10**7,hi)
    return lo,hi
def hull(points):
    ps=sorted(set(points))
    if len(ps)<=2: return ps
    def half(it):
        h=[]
        for x,y in it:
            while len(h)>1:
                a,b=h[-2]; c,d=h[-1]
                if (c-a)*(y-b)>(d-b)*(x-a): break
                h.pop()
            h.append((x,y))
        return h
    return half(ps)[:-1]+half(reversed(ps))[:-1]
def normal(p):
    for (a,b),(x,y) in zip(p,p[1:]+p[:1]):
        k=int(gcd(y-b,a-x))
        if k: yield ((y-b)//k,(a-x)//k)

# 0-1 weighted Walsh sums incident to i, in units of 1/64.
def biasmatrix(m):
    return np.array([[sum((-1)**h*C(k,h)*C(m-k,s-h) for h in range(s+1))
                      for k in range(m+1)] for s in (0,2,4,6)],dtype=np.int64)

def separate(sets,m,target):
    # Exact separation, with the last column a COST to be upper bounded.
    if any(not len(A) for A in sets): return True
    g=len(sets); d=len(target)
    c=np.zeros(d,dtype=np.int64)
    visited=set(); cuts=[]
    for it in range(55):
        rhs=0; new=False
        for j,(A,nj) in enumerate(zip(sets,m)):
            p=A[int(np.argmax(A@c))]
            rhs+=int(nj)*int(p@c)
            key=j,tuple(p)
            if key not in visited:
                visited.add(key); cuts.append([*p,*[-int(h==j) for h in range(g)]])
                new=True
        if c[-1]<=0 and int(target@c)>rhs: return True
        if not new: return False
        res=linprog([*(-target),*m],A_ub=cuts,b_ub=np.zeros(len(cuts)),
                    bounds=[(-1,1)]*(d-1)+[(-1,0)]+[(None,None)]*g,method='highs')
        if not res.success or res.fun >= -1.e-7: return False
        c=np.rint(res.x[:d]*10**6).astype(np.int64)
    return False

def run(n,seconds):
    deadline=time.monotonic()+seconds
    m=n-1; k=np.arange(n+1); cap=col(n,0,n)
    c0=col(m,0,n); c1=col(m,1,n)
    a0=col(n-2,0,m); a1=col(n-2,1,m)
    base,D=family(n); cb,cd=family(m)
    B=np.array([col(n-9,j,n)+col(n-9,9-j,n) for j in range(1,5)])
    BM=biasmatrix(m)
    F=[col(n-8,j,n) for j in range(9)]
    counts=Counter(); ex={}
    def child(l,u,e,r1):
        p=cb+e*cd[0]
        p=p+(r1-p[1])*cd[1]
        if not (l[0]<=e<=u[0] and l[1]<=r1<=u[1]): return []
        xs=np.arange(l[2],u[2]+1)
        if not len(xs): return []
        ps=p+(xs-p[2])[:,None]*cd[2]
        lo,hi=endpoints(ps,cd[3],l,u)
        ok=lo<=hi
        return hull(list(zip(map(int,xs[ok]),map(int,(ps[:,3]+lo)[ok])))+
                    list(zip(map(int,xs[ok]),map(int,(ps[:,3]+hi)[ok]))))
    def local(r,A):
        # u = #minus at weight k with i=+, v = #minus at k+1 with i=-.
        u=A[:-1]; v=(r-A)[1:]
        l=np.maximum(0,u-a1)+np.maximum(0,v-a0)
        h=np.minimum(u,a0)+np.minimum(v,a1)
        if (l>h).any(): return False
        bi=int(r[1]-A[1]); deg=int(r[2]-A[2])
        ones=int(r[1]-bi)
        assert 0<=ones<=m and 0<=deg<=m
        # The positive fold's singleton-layer count is
        # r1-bi-bj+eij. Only three different values are possible.
        polys={z:child(l,h,int(r[0]),ones+z) for z in (-1,0,1)}
        opts=[]
        for both in range(max(0,ones+deg-m),min(ones,deg)+1):
            t=(ones-both,m-ones-deg+2*both,deg-both)
            if all(not nj or polys[z] for z,nj in zip((-1,0,1),t)):
                opts.append(t)
        if not opts: return False
        # For a fixed i the multiplicities depend on |{j: bj=eij=1}|.
        # The same multiplicities must work for ALL directions.
        ds={(1,0),(-1,0),(0,1),(0,-1)}
        for p in polys.values(): ds.update(normal(p))
        X=int((m-2)*u[2]+2*v[2]); Y=int((m-3)*u[3]+3*v[3])
        for a,b in ds:
            hv=[max((a*x+b*y for x,y in polys[z]),default=0) for z in (-1,0,1)]
            opts=[t for t in opts if a*X+b*Y<=t[0]*hv[0]+t[1]*hv[1]+t[2]*hv[2]]
            if not opts: return False
        return True

    def rows(r):
        q=r.copy()
        for j in range(1,n+1): q[j]-=q[j-1]
        assert q[-1]==0
        l=np.maximum(0,r-c1); h=np.minimum(c0,r)
        for bi in (0,1):
            z=q+(r[1]-bi-q[1])*B[0]
            if not l[1]<=z[1]<=h[1]: continue
            for b in range(int(l[2]-z[2]),int(h[2]-z[2])+1):
                p=z+b*B[1]
                ps=p+np.arange(l[3]-p[3],h[3]-p[3]+1)[:,None]*B[2]
                lo,hi=endpoints(ps,B[3],l,h)
                for j in np.flatnonzero(lo<=hi):
                    for c in range(int(lo[j]),int(hi[j])+1):
                        yield ps[j]+c*B[3]

    def process(K,r):
        counts[K,'profiles']+=1
        L=[]; costs=[]; good=[]
        for A in rows(r):
            if time.monotonic()>deadline: return False
            # 105 times a local Parseval charge. At odd level s>=3,
            # sum_i |I_s(i)|/s <= sum_{|S|=s} (64*fhat(S))^2
            # by integrality. The singleton incidence gives its exact square.
            t=64*(BM@(c0[:-1]-2*A[:-1]))
            assert np.all(t%(1<<m)==0)
            a,b,c,d=map(int,t//(1<<m))
            cost=105*a*a+35*abs(b)+21*abs(c)+15*abs(d)
            L.append(A); costs.append(cost)
            good.append(local(r,A))
        counts[K,'rows tested']+=len(L)
        counts[K,'rows surviving']+=sum(good)
        if not any(good): return True
        A=np.array(L)[good]
        V=np.column_stack((A[:,1:5],np.array(costs)[good]))
        target=np.array([*((n-k)*r)[1:5],105*4096],dtype=np.int64)
        if separate([V],[n],target): return True
        counts[K,'surviving profiles']+=1
        for w in range(4):
            if K-(8-2*w)>168: continue
            P,M=F[w],F[8-w]
            if np.any(P>cap-r) or np.any(M>r): continue
            sets=[]; mult=[]
            for nj,p0,m0 in [(8-w,P,0*M),(w,0*P,M),
                              (n-8,col(n-9,w,n),col(n-9,8-w,n))]:
                if not nj: continue
                l=np.maximum(m0,r-c1+(P-p0))
                h=np.minimum(c0-p0,r-(M-m0))
                sets.append(V[((A>=l)&(A<=h)).all(axis=1)])
                mult.append(nj)
            if not separate(sets,mult,target):
                counts[K,'surviving last edges']+=1
                ex.setdefault(K,(w,tuple(map(int,r[:n//2+1]))))
        return True

    # Highest scores first, so that a time-limited run still settles
    # whole score levels. K=178 is not a possible first crossing.
    for K in (176,174,172,170):
        complete=True
        for e in (0,1):
            p=base+e*D[0]
            for a in range(-int(p[1]),int(cap[1]-p[1])+1):
                q=p+a*D[1]
                for b in range(-int(q[2]),int(cap[2]-q[2])+1):
                    c=(140-8*e-6*a-4*b-K)//2
                    r=q+b*D[2]+c*D[3]
                    if ((r>=0)&(r<=cap)).all() and not process(K,r):
                        complete=False; break
                if not complete: break
            if not complete: break
        print(n,K,'complete',complete,
              {s:counts[K,s] for s in ['profiles','rows tested','rows surviving',
                                        'surviving profiles','surviving last edges']},
              'example',ex.get(K),'time',round(time.monotonic()-start,1),flush=True)
        if not complete: break

run(16,190)
if time.monotonic()-start<275: run(17,278-(time.monotonic()-start))
```
