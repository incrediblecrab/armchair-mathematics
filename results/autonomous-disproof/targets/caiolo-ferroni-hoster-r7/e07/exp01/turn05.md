```python
from functools import cache
from itertools import product
from math import comb, factorial
from time import monotonic
import numpy as np

# Quartic discriminant alone does not distinguish four real roots from none.
# Prove it never vanishes on the *continuous* quadrant, and connect to (2,2).
@cache
def gb(n,k,q):
    if not 0<=k<=n: return 0
    if k==0 or k==n: return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

@cache
def span(v,k,s):
    N=(s**v-1)//(s-1)
    if not v<=k<=N: return 0
    return comb(N,k)-sum(gb(v,w,s)*span(w,k,s) for w in range(v))

@cache
def eligible(b,k,c,s):
    return sum(gb(b,v,s)*span(v,k,s)
               for v in range(max(0,k-c+1),min(k,b)+1))

@cache
def segment(n):
    return tuple((-1)**i*comb(n-i,i) for i in range(n//2+1))

def merge(rows,n,chow=False):
    out=[0]*((n-int(chow))//2+1)
    for j in range(n):
        g=n-j
        for v,c in enumerate(segment(g-int(chow))):
            w=c if g%2 else -c
            for u,z in enumerate(rows[j]): out[u+v]=out[u+v]+w*z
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
            for u,z in enumerate(prodF(h,l,q)): rows[h+l][u]+=w*z
    return merge(rows,n)

def grid(a,b,r):
    dq=min(comb(a,2),(r-1)*(a-1))
    ds=(r-1)*(b-1)
    qs=range(2,3+6*dq)
    ss=range(2,3+6*ds)
    A={}
    for i in range(min(r,a)):
        for k in range(r-i):
            A[i,k]=tuple(np.array([gb(a,i,q)*prodF(i,k,q)[u] for q in qs],
                                  dtype=object)[:,None] for u in range((i+k)//2+1))
    special={}
    def rows(j,n):
        out=[[0]*(h//2+1) for h in range(n)]
        for (i,k),left in A.items():
            if i+k>=n: continue
            w=np.array([eligible(j,k,a-i,s) for s in ss],dtype=object)
            if w.any():
                for u,z in enumerate(left): out[i+k][u]=out[i+k][u]+z*w
        for h in range(min(j,max(0,n-a))):
            w=np.array([gb(j,h,s) for s in ss],dtype=object)
            for u,z in enumerate(special[h]): out[a+h][u]=out[a+h][u]+z*w
        return out
    for j in range(min(b,max(0,r-a))):
        special[j]=merge(rows(j,a+j),a+j)
    below=rows(b,r)
    return dq,ds,{R:merge(below,R,True) for R in range(9,r+1)}

def power_axis(V):
    # At indices 0,...,n interpolate an integral-coefficient polynomial.
    # Convert first into the falling-factorial basis, then into powers.
    new=[]
    for i in range(V.shape[0]):
        if not V.any(): break
        f=factorial(i)
        assert not (V[0]%f).any()
        new.append(V[0]//f)
        V=V[1:]-V[:-1]
    n=len(new)
    P=np.zeros((n,len(new[0])),dtype=object)
    P[0]=new[-1]
    for i in range(n-2,-1,-1):
        h=n-1-i
        P[1:h+1]=P[:h]-i*P[1:h+1]
        P[0]=new[i]-i*P[0]
    return P

def shifted(V,dq,ds,den):
    # Integrality in q holds at each integer s. In s the only denominators
    # are from choosing k points; each flag has just one transition from
    # first-type flats to flats containing A, so (R-1)! clears them all.
    Q=power_axis(V[:dq+1,:ds+1])
    return power_axis((Q*den).T).T

from collections import Counter
import sympy as sp
t=sp.Symbol("t")
clock=monotonic()
stats=Counter()
mins={}
failed=[]
done=[]
dims=sorted(((a,b) for a,b in product(range(2,8),repeat=2) if a+b>=9),
            key=lambda p:(p[0]*p[1],sum(p),p))
for a,b in dims:
    r=min(10,a+b)
    dq,ds,Gs=grid(a,b,r)
    for R,G in Gs.items():
        e,d,c,B,A=G
        I=12*A*e-3*B*d+c*c
        J=72*A*c*e+9*B*c*d-27*A*d*d-27*B*B*e-2*c**3
        D=4*I**3-J*J  # 27 times the quartic discriminant.
        dx=min(comb(a,2),(R-1)*(a-1))
        dy=(R-1)*(b-1)
        den=factorial(R-1)
        polys=(shifted(D,6*dx,6*dy,den**6),shifted(A,dx,dy,den),
               shifted(e,dx,dy,den))
        anchors=(int(D[0,0])//27,int(A[0,0]),int(e[0,0]))
        assert D[0,0]%27==0
        neg=tuple(int(np.count_nonzero(P<0)) for P in polys)
        g0=sp.Poly.from_list([int(z[0,0]) for z in reversed(G)],gens=t)
        assert g0.sqf_part().count_roots(-sp.oo,0)==4
        if not any(neg) and min(anchors)>0:
            stats[R,"certified"]+=1
            for label,P,z in zip(("disc","leading","constant"),polys,anchors):
                stats[R,label+" nonzero"]+=int(np.count_nonzero(P))
                mins[R,label]=min(mins.get((R,label),z),z)
        else:
            failed.append((a,b,R,neg))
        stats[R,"examined"]+=1
    done.append((a,b))
    if monotonic()-clock>205: break
print("ordered dimension pairs",done)
print("statistics",sorted(stats.items()))
print("least anchors at (2,2), discriminants without factor 27",sorted(mins.items()))
print("inconclusive (a,b,R,(negative disc,leading,constant coefficients))",failed)
```
