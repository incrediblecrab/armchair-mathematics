```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
from time import monotonic
import numpy as np

# Test all integer field orders >= 2 simultaneously in ranks 5 through 8.
# A negative mixed difference is inconclusive, not a counterexample.
@cache
def gb(n,k,q):
    if not 0 <= k <= n: return 0
    if k in (0,n): return 1
    return gb(n-1,k-1,q) + q**k * gb(n-1,k,q)

@cache
def span(v,k,s):
    N=(s**v-1)//(s-1)
    if not v <= k <= N: return 0
    return comb(N,k)-sum(gb(v,w,s)*span(w,k,s) for w in range(v))

@cache
def eligible(b,k,c,s):
    return sum(gb(b,v,s)*span(v,k,s)
               for v in range(max(0,k-c+1),min(k,b)+1))

@cache
def seg(n):
    return tuple((-1)**i*comb(n-i,i) for i in range(n//2+1))

def merge(rows,n,chow=False):
    out=[0]*((n-int(chow))//2+1)
    for j in range(n):
        g=n-j
        for v,c in enumerate(seg(g-int(chow))):
            w=c if g%2 else -c
            for u,z in enumerate(rows[j]):
                out[u+v]=out[u+v]+w*z
    return tuple(out)

@cache
def prodF(i,k,q):
    n=i+k
    if not n: return (1,)
    rows=[[0]*(j//2+1) for j in range(n)]
    for h in range(i+1):
        for l in range(k+1):
            if h+l==n: continue
            w=gb(i,h,q)*comb(k,l)
            for u,z in enumerate(prodF(h,l,q)):
                rows[h+l][u]+=w*z
    return merge(rows,n)

def bounds(a,b,r):
    # All flag counts are polynomials in q,s by the subspace formulas.
    # The A-flats in a flag are nested, of degrees in q totaling at
    # most binom(a,2), the degree for a complete subspace flag.
    # Every flag of prescribed ranks is also specified by some ordered
    # independent (r-1)-tuple generating its flats at those ranks.
    # Thus growth in s at fixed q is O(s^((r-1)(b-1))), and vice versa.
    return min(comb(a,2),(r-1)*(a-1)), (r-1)*(b-1)

def grids(a,b,rmax):
    mult=2 if rmax<=6 else 4
    dq,ds=bounds(a,b,rmax)
    qs=range(2,3+mult*dq)
    ss=range(2,3+mult*ds)
    A={}
    for i in range(a):
        for k in range(rmax-i):
            A[i,k]=tuple(
                np.array([gb(a,i,q)*prodF(i,k,q)[u] for q in qs],dtype=object)[:,None]
                for u in range((i+k)//2+1))
    special={}
    def rows_below(j,n):
        rows=[[0]*(h//2+1) for h in range(n)]
        for (i,k),left in A.items():
            if i+k>=n: continue
            right=np.array([eligible(j,k,a-i,s) for s in ss],dtype=object)
            if not right.any(): continue
            for u,c in enumerate(left):
                rows[i+k][u]=rows[i+k][u]+c*right
        for h in range(min(j,max(0,n-a))):
            right=np.array([gb(j,h,s) for s in ss],dtype=object)
            for u,c in enumerate(special[h]):
                rows[a+h][u]=rows[a+h][u]+c*right
        return rows
    for j in range(min(b,max(0,rmax-a))):
        special[j]=merge(rows_below(j,a+j),a+j)
    below=rows_below(b,rmax)
    return {r:merge(below,r,True) for r in range(5,rmax+1)}

def newton(V,dq,ds):
    # Coefficients in binom(q-2,i)*binom(s-2,j).
    V=V[:dq+1,:ds+1]
    C=np.empty_like(V)
    for j in range(ds+1):
        C[:,j]=V[:,0]
        if j<ds: V=V[:,1:]-V[:,:-1]
    D=np.empty_like(C)
    for i in range(dq+1):
        D[i,:]=C[0,:]
        if i<dq: C=C[1:,:]-C[:-1,:]
    return D

def prime_power(n):
    p=next((k for k in range(2,n+1) if n%k==0),n)
    while n%p==0: n//=p
    return n==1

clock=monotonic()
stats=Counter()
mins={}
failed=[]
done=[]
for a,b in product(range(2,8),repeat=2):
    rmax=min(8,a+b)
    if rmax<5: continue
    for r,G in grids(a,b,rmax).items():
        if (a,b,r)==(2,3,5):
            assert tuple(z[0,0] for z in G)==(91,1241,637)
        c0,c1,c2=G[:3]
        if len(G)==3:
            delta=c1*c1-4*c0*c2
            mult=2
        else:
            c3=G[3]
            delta=c2*c2*c1*c1-4*c3*c1**3-4*c2**3*c0-27*c3*c3*c0*c0+18*c3*c2*c1*c0
            mult=4
        dq,ds=bounds(a,b,r)
        C=newton(delta,mult*dq,mult*ds)
        L=newton(G[-1],dq,ds)
        neg=int(np.count_nonzero(C<0))
        nlead=int(np.count_nonzero(L<0))
        if not neg and not nlead and C[0,0]>0 and L[0,0]>0:
            stats[r,"certified"]+=1
            stats[r,"nonzero discriminant differences"]+=int(np.count_nonzero(C))
            stats[r,"nonzero leading differences"]+=int(np.count_nonzero(L))
            for tag,z in (("delta anchor",C[0,0]),("leading anchor",L[0,0])):
                mins[r,tag]=min(mins.get((r,tag),z),z)
        else:
            failed.append((a,b,r,neg,nlead))
            for i,j in zip(*np.where(delta<0)):
                q,s=int(i)+2,int(j)+2
                if prime_power(q) and prime_power(s):
                    g=tuple(z[i,j] for z in G)
                    d=r-1
                    H=tuple(sum(z*comb(d-2*k,t-k) for k,z in enumerate(g)
                                if 0<=t-k<=d-2*k) for t in range(d+1))
                    print("HIT (a,q,b,s,R)",(a,q,b,s,r),"gamma",g,
                          "H ascending",H,"discriminant",delta[i,j],flush=True)
                    raise SystemExit
        stats[r,"examined"]+=1
    done.append((a,b))
    if monotonic()-clock>220: break

print("completed (a,b)",done)
print("statistics",sorted(stats.items()))
print("minimum anchors among certificates",sorted(mins.items()))
print("inconclusive (a,b,r,negative discriminant differences,negative leading differences)",failed)
```
