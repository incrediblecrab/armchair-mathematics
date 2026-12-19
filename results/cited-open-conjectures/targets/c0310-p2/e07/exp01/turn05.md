```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, factorial, prod

# Couple ALL allocations of total shift L, not just permutations of a
# single partition. An isolated +3 can have zero upper-set denominator
# at rank 4. The coupled comparison borrows its uncrossed +2,+1 terms.
# For b[n,d]=w[n,d](1)/(n-1)!, theta[n,d]=d!*b[n,d] is log-concave
# in d by real-rootedness/Newton, and TP2 in n,d by the recurrence.
# Thus prod theta increases when an inversion is swapped, or when one
# unit is transferred from a larger earlier pile to a smaller later pile.
def alloc(r,L):
    if r==1:
        yield (L,)
    else:
        for i in range(L+1):
            for d in alloc(r-1,L-i):
                yield (i,)+d

def order(r,L):
    ds=list(alloc(r,L))
    ds.sort(key=lambda d:sum(i*k for i,k in enumerate(d)),reverse=True)
    parents=[]
    for d in ds:
        targets=set()
        for i,j in combinations(range(r),2):
            if d[i]>d[j]:
                f=list(d)
                f[i],f[j]=f[j],f[i]
                targets.add(tuple(f))
                f=list(d)
                f[i]-=1
                f[j]+=1
                targets.add(tuple(f))
        parents.append(sum(1<<ds.index(f) for f in targets))
    masks=[0]
    for i,par in enumerate(parents):
        masks += [a | (1<<i) for a in masks if a&par==par]
    return ds,masks[1:]

# Delta(N+(1+e)d); gaps g_i=N[i+1]-N[i]-1. Monomials packed in
# base 16 (these ranks have Vandermonde degree <16).
def delta_jet(d,K):
    r=len(d)
    out=[{0:1}]+[{} for _ in range(K)]
    for i,j in combinations(range(r),2):
        s=d[j]-d[i]
        nxt=[{} for _ in out]
        for k,poly in enumerate(out):
            for m,c in poly.items():
                dest=nxt[k]
                dest[m]=dest.get(m,0)+(j-i+s)*c
                for a in range(i,j):
                    u=m+(1<<(4*a))
                    dest[u]=dest.get(u,0)+c
                if k<K and s:
                    dest=nxt[k+1]
                    dest[m]=dest.get(m,0)+s*c
        out=nxt
    return out

def caps_for(r,L):
    ds,masks=order(r,L)
    K=4-L
    mats=[delta_jet(d,K) for d in ds]
    mons=sorted(set().union(*(z.keys() for mat in mats for z in mat)))
    fac=[factorial(L)//prod(factorial(k) for k in d) for d in ds]
    # Four bounds per Taylor order: signed upper/lower and positive/
    # negative parts. Only the latter need be used after differentiating
    # a path weight. Signs at collision are never assumed.
    caps=[[F(0)]*4 for _ in range(K+1)]
    worst=None
    for mask in masks:
        ids=[i for i in range(len(ds)) if mask>>i&1]
        for m in mons:
            den=sum(fac[i]*mats[i][0].get(m,0) for i in ids)
            for k in range(K+1):
                vals=[fac[i]*mats[i][k].get(m,0) for i in ids]
                P=sum(v for v in vals if v>0)
                N=-sum(v for v in vals if v<0)
                nums=(P-N,N-P,P,N)
                if den<0 or (den==0 and (P or N)):
                    if worst is None:
                        worst=(tuple(ds[i] for i in ids),m,k,den,P,N)
                    continue
                if den:
                    for j,v in enumerate(nums):
                        if v>den*caps[k][j]:
                            caps[k][j]=F(v,den)
    print("r,L",r,L,"allocations,upper sets",len(ds),len(masks),
          "caps (+signed,-signed,+part,-part)",caps,"obstruction",worst,flush=True)
    return None if worst is not None else caps

import sympy as sp
z=sp.Symbol("z")

def derivative_cap(caps,L,k,U,neg=False):
    j=int(neg)
    return caps[L][k][j]+sum(
        caps[L][k-h][2+j]*(L*U)**h/factorial(h) for h in range(1,k+1))

@cache
def H(n):
    return sum((F(1,i) for i in range(1,n+1)),F(0))

def margins(r,caps,U,Q):
    B=comb(r,2)
    def cost(L,k,negative=False):
        return derivative_cap(caps,L,k,U,negative)
    e3=Q(3)+B-cost(3,1)
    e2=e3*Q(2)+comb(B,2)-2-B*cost(2,1)-cost(2,2,True)
    h=1-comb(B,2)
    e1=(e2*Q(1)+comb(B,3)-B-F(1,2)
        -abs(h)*cost(1,1,h>0)-B*cost(1,2,True)-cost(1,3))
    return e3,e2,e1

def certify(r,caps):
    U=3+z
    # For M>=64 use Q_L >= M*U_M/(2*(L+1)), U_M>=3.
    def tail(M):
        return [sp.Poly(p,z) for p in margins(r,caps,U,lambda L:M*U/(2*(L+1)))]
    lo,hi=63,64
    while not all(min(p.all_coeffs())>=0 for p in tail(hi)):
        hi*=2
        if hi>8192: raise ArithmeticError("tail threshold above 8192")
    while hi-lo>1:
        mid=(lo+hi)//2
        if all(min(p.all_coeffs())>=0 for p in tail(mid)):
            hi=mid
        else:
            lo=mid
    def q(M,L):
        return max(0,F(M+L,L+1)*(H(M+L)-H(2*L+1)))
    fail=[m for m in range(r,hi)
          if min(margins(r,caps,H(m)-1,lambda L:q(m,L)))<0]
    print("rank",r,"uniform tail",hi,"growth-failing M ranges",
          [(m,next(i-1 for i in range(m,hi+1) if i not in fail))
           for m in fail if m-1 not in fail],"exception count before D filter",
          sum(comb(m-1,r-1) for m in fail),flush=True)
    return fail

@cache
def f(n):
    v=[1,0,0,0,0]
    for i in range(1,n+1):
        a=n+1-i
        v=[a*v[k]+(i*v[k-1] if k else 0) for k in range(5)]
    return v

def direct(r,fail):
    if not fail: return
    total=sum(comb(m-1,r-1) for m in fail)
    if total>2500000:
        print("finite region not exhausted; computing its two boundary slices instead",flush=True)
        ms=sorted({min(fail),max(fail)})
    else:
        ms=fail
    # At fixed maximum, precompute smaller minors only, never store the
    # rank-r minors. Normalize by removing factorials common to each
    # input column to keep integer sizes small (factorial divided by
    # a common denominator of its five normalized coefficients).
    from math import gcd
    scale={}
    def col(n):
        if n not in scale:
            scale[n]=gcd(*(c for i in range(r) for c in f(n-1+i)))
        return scale[n]
    @cache
    def ent(n,i):
        return tuple(v//col(n) for v in f(n-1+i))
    @cache
    def sub(N):
        if not N: return (1,0,0,0,0)
        i=len(N)-1
        v=[0]*5
        for j,n in enumerate(N):
            a,b=ent(n,i),sub(N[:j]+N[j+1:])
            s=(-1)**(i+j)
            for k in range(5):
                v[k]+=s*sum(a[h]*b[k-h] for h in range(k+1))
        return tuple(v)
    least=None
    count=zero=neg=0
    for m in ms:
        for prefix in combinations(range(1,m),r-1):
            N=prefix+(m,)
            D=sum(N)-r+comb(r,2)
            if D<8: continue
            c=0
            for j,n in enumerate(N):
                a,b=ent(n,r-1),sub(N[:j]+N[j+1:])
                c+=(-1)**(r-1+j)*sum(a[h]*b[4-h] for h in range(5))
            count+=1
            if c<=0:
                print("full quartic J=",tuple(n-1 for n in N),"I=",tuple(range(r)),
                      "D=",D,"coefficient",c*prod(map(col,N)),flush=True)
            zero+=c==0
            neg+=c<0
            if least is None or c<=least[0]:
                v=c*prod(map(col,N))
                if least is None or v<least[0]: least=(v,N)
    print("direct count,negative,zero,minimum",count,neg,zero,least,flush=True)

for r in (3,4):
    caps={L:caps_for(r,L) for L in (1,2,3)}
    if all(v is not None for v in caps.values()):
        fail=certify(r,caps)
        if r==4:
            direct(r,fail)
```
