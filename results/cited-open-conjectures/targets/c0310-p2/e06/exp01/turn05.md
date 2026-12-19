```python
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from fractions import Fraction

# Regroup the same expansion before taking the cubic, using x=log(G').
# In the old exponent coordinate u=G, put v=(1-t)t exp((1-t)u)/(1-t exp((1-t)u)).
# dx/du=1+v, dv/dx=v-tv/(1+v), v(0)=t. Thus modulo t^4,
# 1+v=1+t exp(x)-t^2 x exp(x)+t^3[(x^2/2-1)exp(x)+exp(2x)].
# C_n(x)=G^(n)(z), C_1=exp(x), C_(n+1)=exp(x)(1+v) dC_n/dx.
# x'(0)=1+t, so the consecutive-row determinant picks up (1+t)^binom(r,2).
# The common (1-t)^sum(N) and its large signed corrections are now absorbed.

@cache
def column(n):
    # (t-degree, extra exponent, divided-power degree h) : coefficient of
    # t^k exp((n+s)x) x^h/h!. No fractions occur.
    if n==1:
        return {(0,0,0):1}
    out={}
    for (k,s,h),a in column(n-1).items():
        for l,b in ((h,(n-1+s)*a),(h-1,a)):
            if l<0: continue
            for dk,ds,dh,c in ((0,0,0,1),(1,1,0,1),(2,1,1,-1),
                               (3,1,2,1),(3,1,0,-1),(3,2,0,1)):
                if k+dk<=3:
                    key=(k+dk,s+ds,l+dh)
                    out[key]=out.get(key,0)+b*c*comb(l+dh,dh)
    return {key:v for key,v in out.items() if v}

@cache
def pieces(n,k,r):
    a=column(n)
    out={}
    for (q,s,h),b in a.items():
        if q!=k: continue
        v=out.setdefault(s,[0]*r)
        for i in range(h,r):
            v[i]+=b*comb(i,h)*(n+s)**(i-h)
    return tuple((s,tuple(v)) for s,v in out.items())

def det(cols):
    A=[list(row) for row in zip(*cols)]
    sign=last=1
    for i in range(len(A)-1):
        p=next((p for p in range(i,len(A)) if A[p][i]),None)
        if p is None: return 0
        if p!=i:
            A[p],A[i]=A[i],A[p]
            sign=-sign
        x=A[i][i]
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                A[j][k]=(x*A[j][k]-A[j][i]*A[i][k])//last
        last=x
    return sign*A[-1][-1]

@cache
def allocations(r,k):
    return tuple(tuple(u.count(i) for i in range(r))
                 for u in combinations_with_replacement(range(r),k))

@cache
def path(n,k):
    if k<n or k>2*n-1: return 0
    if n==1: return int(k==1)
    return (k-1)*path(n-1,k-1)+(k-2)*path(n-1,k-2)

def expanded(J):
    N=tuple(j+1 for j in J)
    r=len(N)
    B=comb(r,2)
    g={}
    for d in range(min(B,3)+1):
        for ks in allocations(r,3-d):
            for choice in product(*(pieces(n,k,r) for n,k in zip(N,ks))):
                K=tuple(sorted(n+s for n,(s,v) in zip(N,choice)))
                value=comb(B,d)*det([v for s,v in choice])
                g[K]=g.get(K,0)+value
    layers=[0]*4
    for K,v in g.items():
        L=sum(K)-sum(N)
        layers[L]+=v
        if L==3:
            delta=prod(b-a for a,b in combinations(K,2))
            z=delta*det([[path(n,k) for n in N] for k in K])
            assert z==v and z>=0,(J,K,z,v)
    return g,layers

@cache
def f(n):
    v=[1,0,0,0]
    for h in range(1,n+1):
        v=[(n+1-h)*x+(h*v[k-1] if k else 0) for k,x in enumerate(v)]
    return v

def original(J):
    @cache
    def minor(m):
        if not m: return (1,0,0,0)
        i=m.bit_count()-1
        v=[0]*4
        for j,x in enumerate(J):
            if m>>j&1:
                a,b=f(i+x),minor(m^(1<<j))
                sg=(-1)**((m>>(j+1)).bit_count())
                for k in range(4):
                    v[k]+=sg*sum(a[h]*b[k-h] for h in range(k+1))
        return v
    return minor((1<<len(J))-1)[3]

cases={J for r in range(1,6) for J in combinations(range(12),r)
       if sum(J)+comb(r,2)>=6}
for r in (2,3,4,5,7,9):
    for a in (0,4,24,64):
        for h in (1,3,9):
            J=tuple(a+h*j for j in range(r))
            if sum(J)+comb(r,2)>=6: cases.add(J)
    cases.add(tuple(range(r-1))+(100,))
stats=[0]*6
first={}
worst=None
for J in sorted(cases):
    g,A=expanded(J)
    c=sum(A)
    assert c==original(J)
    if c<0:
        print("NEGATIVE VERIFIED:",J,c)
        break
    deficit=-sum(min(0,v) for v in g.values())
    flags=(A[1]<0,A[2]<0,sum(A[:3])<0,deficit>A[3],
           any(v<0 for K,v in g.items() if len(set(K))<len(K)),c==0)
    for i,flag in enumerate(flags):
        stats[i]+=flag
        if flag and i not in first: first[i]=(J,A,deficit,c)
    if A[3]>0:
        q=(Fraction(deficit,A[3]),J,A)
        if worst is None or q>worst: worst=q
    if J in ((2,3),(0,1,2),(0,2,4),(3,4),(0,1,2,3,4,5,6)):
        print("J, cubic by new shift size 0..3, sum, total negative endpoint mass:",
              J,A,c,deficit)
else:
    print("verified exact product cubic and every size-three path determinant for",
          len(cases),"column sets; no negative cubic")
print("counts: negative L1 / negative L2 / negative net lower / "
      "size3 alone insufficient for all negative endpoint groups / "
      "negative repeated endpoint group / zero cubic:",stats)
print("first witnesses:",first)
print("largest deficit / nonzero size3:",worst)
```
