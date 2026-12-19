```python
from itertools import product, combinations
from functools import lru_cache
from math import comb, prod, gcd
from time import monotonic

p=65537
rho=(0,1,4,6,9)
@lru_cache(None)
def C(k,n):
    if k<0:return ()
    if n==1:return ((k,),)
    return tuple((i,)+u for i in range(k+1) for u in C(k-i,n-1))
@lru_cache(None)
def A(k,n):return tuple(u for i in range(k+1) for u in C(i,n))
@lru_cache(None)
def inc(u,j,k):return u[:j]+(u[j]+k,)+u[j+1:] if j<len(u) else u
def bad(u,b,c):return (not u[0] and b[0]+c[0]>0) or (not u[1] and b[1]+c[1]>1)
def add(v,i,x):
    x=v.get(i,0)+x
    if x:v[i]=x
    else:v.pop(i,None)
def prim(v):
    if v:
        g=gcd(*v.values())
        if g>1:
            for j in v:v[j]//=g
    return v
def cancel(v,w,i):
    a,b=v[i],w[i]
    g=gcd(a,b);a//=g;b//=g
    if b!=1:
        for j in v:v[j]*=b
    for j,x in w.items():add(v,j,-a*x)
    return prim(v)
def reduce(v,B,limit):
    while v:
        i=min(v)
        if i>=limit or i not in B:break
        cancel(v,B[i],i)
    return v
def echelon(rows,n):
    B={}
    for v in sorted(rows,key=len):
        v=reduce(v.copy(),B,n)
        if v:B[min(v)]=v
    return B
@lru_cache(None)
def expand(a):
    return [(b,(-1)**sum(b)*prod(comb(i,j) for i,j in zip(a,b)))
            for b in product(*(range(i+1) for i in a[:4]))]
def build(t,H,S,sg):
    D=[(u,b,c) for u,b,c in product(A(t-1,5),A(H,4),A(S,4))
       if bad(u,b,c) and (not sg or b<c or (b==c and sg>0))]
    idx={x:i for i,x in enumerate(D)}
    n=len(D)
    def put(v,u,b,c,x,off=0):
        if not bad(u,b,c):return
        if sg:
            if b==c and sg<0:return
            if b>c:b,c,x=c,b,x*sg
        add(v,off+idx[u,b,c],x)
    M=[]
    for a,z in product(C(H,5),C(S,5)):
        if sg and a>z:continue
        J=[j for j in range(5) if a[j]+z[j]==0]
        for v in A(t-1-len(J),5):
            row={}
            for mask in range(1<<len(J)):
                u=v
                for i,j in enumerate(J):
                    if mask>>i&1:u=inc(u,j,1)
                for b,x in expand(a):
                    for c,y in expand(z):put(row,u,b,c,(-1)**mask.bit_count()*x*y)
            if row:M.append(row)
    K=[]
    for (k,h,s),(l,g,a) in combinations(product(range(1,t),range(H+1),range(S+1)),2):
        if k+l>t or h+g>H or s+a>S:continue
        for u,b,c in product(C(t-k-l,5),C(H-h-g,4),C(S-s-a,4)):
            if not bad(u,b,c):continue
            row={}
            for j in range(5):
                if j<4 or g+a==0:
                    x=inc(u,j,l),inc(b,j,g),inc(c,j,a)
                    put(row,*x,1);put(row,*x,rho[j]+11*(u[j]+l),n)
                if j<4 or h+s==0:
                    x=inc(u,j,k),inc(b,j,h),inc(c,j,s)
                    put(row,*x,-1);put(row,*x,-rho[j]-11*(u[j]+k),n)
            put(row,u,b,c,-11*(l-k),n)
            if row:K.append(row)
    return n,M,K
def pencil(n,M,K):
    # A packed vector represents C+qL. A residual (0,L) produces the
    # constant L by division by q. All reductions use rational constants.
    constants=echelon(M,n)
    start=len(constants)
    rounds=[]
    while True:
        B=constants.copy()
        tail=[]
        for v in sorted(K,key=len):
            v=reduce(v.copy(),B,n)
            if not v:continue
            i=min(v)
            if i<n:B[i]=v
            else:tail.append({j-n:a for j,a in v.items()})
        before=len(constants)
        for v in sorted(tail,key=len):
            v=reduce(v,constants,n)
            if v:constants[min(v)]=v
        rounds.append((before,len(B),len(tail),len(constants)-before))
        if len(constants)==before:return start,len(B),rounds
tic=monotonic()
for sg in (1,-1):
    n,M,K=build(3,2,2,sg)
    expected=390 if sg==1 else 377
    rm,rf,rounds=pencil(n,M,K)
    print("t3 centered (2,2), sign",sg,"joint forbidden coords",n,
          "PM rank",rm,"formal projected full rank",rf,
          "rounds (constant rank,C-pivots,tails,new constants)",rounds,
          "sec",round(monotonic()-tic,2),flush=True)
    assert rf==expected,(rf,expected)
```
