```python
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic

# Independently audit the part-split leaders from the actual filling
# inequalities, without the part recursion or its ordinary-shape shortcut.
#
# Number rows from 0. Encode a row by east steps at heights entry+i,
# ending at (lambda_i,t-1+i). Rows with mu_i>0 start at (mu_i,i).
# In each remaining row remove its first east step: its new source is
# (1,y), where y is that first entry+i. Nonintersection of adjacent paths
# is exactly the weak column inequality. The free source heights increase
# strictly and are at least r=len(mu). Conversely these conditions recover
# one filling, including the removed diagonal entries. For a tip bound
# <=u, change just the height of the first sink to u.
#
# Sum the LGV determinants over the free sources using the Pfaffian
# minor-summation identity (an all-ones strict upper triangle has every
# even principal Pfaffian equal to 1).

@lru_cache(None)
def paths(dx,dy):
    return comb(dx+dy,dx) if dx>=0 and dy>=0 else 0

def pf(A):
    A=[row[:] for row in A]
    n=len(A)
    if not n:
        return 1
    sign=prev=1
    for k in range(0,n,2):
        j=next((j for j in range(k+1,n) if A[k][j]),None)
        if j is None:
            return 0
        if j!=k+1:
            A[k+1],A[j]=A[j],A[k+1]
            for row in A:
                row[k+1],row[j]=row[j],row[k+1]
            sign=-sign
        pivot=A[k][k+1]
        if k+2==n:
            return sign*pivot
        for i in range(k+2,n):
            for j in range(i+1,n):
                z=pivot*A[i][j]-A[k][i]*A[k+1][j]+A[k][j]*A[k+1][i]
                q,rem=divmod(z,prev)
                assert not rem
                A[i][j],A[j][i]=q,-q
        prev=pivot

def coefficients(L,a,t):
    # The first sink occurs in only one row/column of the Pfaffian.
    # Return its linear-functional weights on the fixed and free sources.
    l,r=len(L),len(a)
    odd=(l-r)%2
    m=l+r+odd
    A=[[0]*m for _ in range(m)]
    def put(i,j,v):
        A[i][j],A[j][i]=v,-v
    for i,ai in enumerate(a):
        for j in range(1,l):
            put(i,r+j,paths(L[j]-ai,t-1+j-i))
    Y=range(r,t+l-1)
    rows=[tuple(paths(L[j]-1,t-1+j-y) for j in range(1,l)) for y in Y]
    tot=[0]*(l-1)
    K=[[0]*(l-1) for _ in tot]
    for v in rows:
        for i in range(l-1):
            for j in range(i+1,l-1):
                K[i][j]+=tot[i]*v[j]-tot[j]*v[i]
        for j,b in enumerate(v):
            tot[j]+=b
    for i in range(l-1):
        for j in range(i+1,l-1):
            put(r+1+i,r+1+j,K[i][j])
        if odd:
            put(r+1+i,m-1,tot[i])
    sign=(-1)**(r*(r-1)//2)
    cof=[]
    for i in range(m):
        if i==r:
            cof.append(0)
            continue
        keep=[j for j in range(m) if j not in (i,r)]
        minor=[[A[j][k] for k in keep] for j in keep]
        cof.append(sign*(-1)**(i+r+1)*pf(minor))
    pref=[0]*(l-1)
    free=[]
    for v in rows:
        free.append((cof[-1] if odd else 0)+sum(
            cof[r+1+j]*(tot[j]-2*pref[j]-b) for j,b in enumerate(v)))
        for j,b in enumerate(v):
            pref[j]+=b
    return cof[:r],free

def flagged(L,a,u,fixed,free):
    return (sum(c*paths(L[0]-ai,u-i) for i,(ai,c) in enumerate(zip(a,fixed)))
            +sum(c*paths(L[0]-1,u-y) for y,c in enumerate(free,len(a)) if y<=u))

def direct(L,a,t):
    cells=[(i,i+k) for i,l in enumerate(L) for k in range(a[i] if i<len(a) else 0,l)]
    where={p:i for i,p in enumerate(cells)}
    nb=[(s,where[p]) for s,(i,j) in enumerate(cells)
        for p in ((i+1,j),(i,j+1)) if p in where]
    count=[0]*t
    tip=where[0,L[0]-1]
    for v in product(range(t),repeat=len(cells)):
        if all(v[i]<=v[j] for i,j in nb):
            count[v[tip]]+=1
    return count

for L,a in [((1,),()),((3,1),()),((3,2,1),(1,)),((4,3,1),(2,)),
            ((4,3,2,1),(3,1)),((5,3,1),(4,2,1)),((5,4,3),(4,2,1))]:
    for t in (1,2,3):
        F,V=coefficients(L,a,t)
        z=[flagged(L,a,u,F,V) for u in range(-1,t)]
        assert [y-x for x,y in zip(z,z[1:])]==direct(L,a,t),(L,a,t,z)
print("independent path counts match brute force for every tip value in 21 tests",flush=True)

def differences(v):
    c=[]
    while v:
        c.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    while c and not c[-1]:
        c.pop()
    return c

def audit(L,a,known=None,point=None):
    n=sum(L)-sum(a)
    fixed0=[0]*len(a)
    free0=[0]*max(0,n-len(a))
    P=[0]
    for t in range(1,2*n):
        fixed,free=coefficients(L,a,t)
        if t<=n:
            P.append(flagged(L,a,t-1,fixed,free))
        if t>=n:
            # For fixed u<n, the count with tip exactly u has degree at
            # most n-1 in t: threshold chains use at most n distinct labels,
            # one of which is fixed. Extrapolate from t=n,...,2n-1 to t=0.
            i=t-n
            w=(-1)**i*comb(n+i-1,i)*comb(2*n-1,n-1-i)
            for j,b in enumerate(fixed):
                fixed0[j]+=w*b
            for j in range(len(free0)):
                free0[j]+=w*free[j]
    Z=[flagged(L,a,u,fixed0,free0) for u in range(-1,n)]
    h=differences([b-a for a,b in zip(Z,Z[1:])])
    B=[h[0]]
    for j in range(1,len(h)):
        B=[p+q for p,q in zip(B+[0],[0]+B)]
        B[0]+=(-1)**j*h[j]
    c=differences(P)
    assert len(c)==n+1 and c[0]==0 and c[1]==1 and min(c[1:])>0
    slope=sum(Q((-1)**(j-1)*v,j) for j,v in enumerate(c) if j)
    d=len(B)-1
    integral=sum(Q(b,(d+1)*comb(d,i)) for i,b in enumerate(B))
    assert slope==integral,(L,a,slope,integral)
    if known is not None:
        assert (d,[(i,b) for i,b in enumerate(B) if b])==known
    if point is not None:
        x,answer=point
        z=sum(v*(x-1)**j for j,v in enumerate(h))
        assert z==answer,(L,a,z,answer)
    print("lambda",L,"mu",a,"cells",n,"density degree",d,
          "Bernstein positives",sum(b>0 for b in B),"negatives",sum(b<0 for b in B),
          "strict-chain slope",slope,"maximal chain count",c[-1],flush=True)

start=monotonic()
audit((3,2,1),(1,),point=(Q(3,4),Q(15,128)))
audit((30,29,28,25,23,16,5,4,3),(23,18,17,11,10,2),
      known=(34,[(23,2),(24,24),(25,5),(26,1)]))
audit((42,41,39,38,36,34,29,19,15,2,1),(39,36,35,34,33,29,19,14,1),
      known=(43,[(32,1),(33,3)]))
audit((106,105,9,7,5,3,1),(8,5,2),
      point=(Q(1,8),Q(1139736902411164316289943753817637721262138509570891453655146694175946442052999188800565899917185,2**634)))
audit((193,192,4,2,1),(65,2),point=(Q(1,8),Q(103243,2**586)))
print("elapsed",round(monotonic()-start,1),flush=True)
```
