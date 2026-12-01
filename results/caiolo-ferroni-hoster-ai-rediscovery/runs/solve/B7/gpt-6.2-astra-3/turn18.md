```python
from math import comb, prod, isqrt
from functools import lru_cache as memo
import random

# Flag constraints on rational subspaces: extend V by l unconstrained
# dimensions, then truncate; repeat. A flat with intersection A and
# quotient image of dimension j has [l choose j]_q q^((dim V-dim A)j) lifts.
@memo(None)
def Q(n,j,q):
    if j in (0,n):return 1
    if q==1:return comb(n,j)
    return prod(q**(n-i)-1 for i in range(j))//prod(q**(j-i)-1 for i in range(j))
def rank(T):return T[-1][1] if T else 0
def dim(T):return sum(l for l,r in T)
def ext(A,l,r):
    if l==0 and rank(A)==r:return A
    if A and (len(A)==1 or rank(A)==rank(A[:-1])+A[-1][0]) and rank(A)==rank(A[:-1])+A[-1][0]:
        return ext(A[:-1],A[-1][0]+l,r)
    return A+((l,r),)
@memo(None)
def flats(T,q):
    if not T:return (((),1),)
    l,r=T[-1];P=T[:-1];n=dim(P);lo={T:1}
    for A,c in flats(P,q):
        a=rank(A)
        for j in range(min(l,r-a-1)+1):
            V=ext(A,j,a+j)
            lo[V]=lo.get(V,0)+c*Q(l,j,q)*q**((n-dim(A))*j)
    return tuple(lo.items())
@memo(None)
def FH(T,q):
    r=rank(T)
    if not r:return ((1,),(1,))
    f=[0]*(r+1);h=[0]*r
    for A,c in flats(T,q):
        d=r-rank(A)
        if not d:continue
        for i,v in enumerate(FH(A,q)[0]):
            z=v*c*(-1)**(d+1);f[i]+=z;h[i]+=z
            if i+d+1<=r:f[i+d+1]-=z
            if i+d<r:h[i+d]-=z
    for i in range(1,r+1):f[i]+=f[i-1]
    for i in range(1,r):h[i]+=h[i-1]
    assert h==h[::-1]
    return tuple(f),tuple(h)
def check(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    m=len(g)-1;pn,pd=0,1
    for i in range(1,m):
        L=1<<max(16,16+(g[i+1].bit_length()-g[i-1].bit_length()+1)//2)
        a=isqrt(g[i-1]*L*L//g[i+1])
        if a*pd<=pn*L or sum(b*(-a)**j*L**(m-j) for j,b in enumerate(g))*(-1)**i<=0:break
        pn,pd=a,L
    else:return True
    import sympy as sp
    p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
    return sum(k*v.count_roots(-sp.oo,0) for v,k in p.sqf_list()[1])==m
random.seed(27835);cnt=0
for it in range(1200):
    q=random.choice([1,2,7,127])
    T=()
    for _ in range(random.randint(2,5)):
        l=random.randint(1,9)
        r=random.randint(min(rank(T)+1,17),min(17,rank(T)+l))
        T=ext(T,l,r)
    if rank(T)>=5:
        if not check(FH(T,q)[1]):print("flag constraint failure",q,T);break
        cnt+=1
    if it%15==0:FH.cache_clear();flats.cache_clear()
else:print("exact flag constraint tests",cnt)
```
