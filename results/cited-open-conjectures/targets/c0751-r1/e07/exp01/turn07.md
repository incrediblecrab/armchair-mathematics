```python
from math import gcd
from collections import Counter
from functools import lru_cache

def bits(f):
    while f:
        b=f&-f
        yield b.bit_length()-1
        f-=b

def mul(a,b):
    if b.bit_count()>a.bit_count():
        a,b=b,a
    f=0
    for j in bits(b):
        f ^= a<<j
    return f

def rev(a,n):
    assert a.bit_length()<=n
    return int(f"{a:0{n}b}"[::-1],2)

@lru_cache(None)
def dil(a,s):
    return sum(1<<(s*j) for j in bits(a))

def divrem(a,b):
    q=0
    while a.bit_length()>=b.bit_length():
        j=a.bit_length()-b.bit_length()
        a^=b<<j
        q^=1<<j
    return q,a

def pgcd(a,b):
    while b:
        a,b=b,divrem(a,b)[1]
    return a

ODD=sum(1<<j for j in range(1,401,2))
def oddpart(f):
    return divrem(f,pgcd(f,(f&ODD)>>1))[0]

def qclasses(W,u,r):
    U,R=dil(u,3),dil(r,3)
    p=mul(U,R)
    nq=W+2-max(U.bit_length(),R.bit_length())
    rows=[0]*(2*W+1)
    for i in bits(p):
        for j in range(nq):
            rows[i+2*j]|=1<<j
    eq=[a for i,a in enumerate(rows) if (i-W)%11]
    for g,omit in ((R,(W+1)//2),(U,(W-1)//2)):
        for t in (0,omit,W):
            eq.append(sum(1<<(t-i) for i in bits(g) if 0<=t-i<nq))
    b={}
    for v in eq:
        while v:
            j=v.bit_length()-1
            if j not in b:
                b[j]=v
                break
            v^=b[j]
    span=[0]
    for j in range(nq):
        if j in b: continue
        v=1<<j
        for i,row in sorted(b.items()):
            v|=((row&v).bit_count()%2)<<i
        span += [v^a for a in span]
    assert all(not ((q&v).bit_count()%2) for q in span for v in eq)
    return {oddpart(q) for q in span if q}

def project(A,p,q):
    f=0
    for i,a in enumerate(A):
        f |= dil(a,q)<<(p*i-min(0,3*p))
    return f

# Odd x-index coefficients of AB give A1/B1=A0/B0 and A2/B2=A3/B3.
# For monomial u,r, these two ratios are identical, so A and B differ
# by a global z translation. Their z shadows have the SAME endpoints:
# no nontrivial translation can survive. This closes all 858 k=5 branches.
# For nonmonomial ratios left at k=10 use full bivariate factorization.
# Write A=G U^2, B=G V^2 with coprime U,V. Equal outer autocorrelations
# imply V=reverse(U) in their common bounding box (units fixed by the
# equal A,B boxes). If U has x-degree 0, it and V must be reciprocals
# on the same interval; none of our nonmonomial ratios has this property.
# Thus G,U,V each have x-degree 1. For m=deg_z U and f=common factor of
# U0,V0, write U0=f*u, V0=f*r, U1=rev(V0), V1=rev(U0).
# The extreme-column identities give G0=K*u, rev(G1)=K*r and T=K*f^2.
# Finally E/A = M+(B/A)M* is X Z times a rational square in PHYSICAL
# coordinates. The lowest-x leading coefficient inherits this condition.
# In normalized z coordinates this says T(z^3) Q(z) is a square.
# Since T=K*f^2, test oddpart(K(z^3)) against the computed Q classes.
n,W=22,65
small=[(1,5),(1,10),(1,20),(1,40),(1,80),(2,5),(4,5),(5,8),
       (5,16),(5,32),(5,64)]
ratios=sorted(set(small+[(r,u) for u,r in small]))
ends={(1,4,1,4),(8,2,8,2)}|{(a,a,rev(a,4),rev(a,4)) for a in range(1,16)}
pencils=sorted(((p,q) for q in (1,2,3) for p in range(-n+1,n)
                if p and gcd(abs(p),q)==1),key=lambda d:(abs(d[0])+d[1],d))
live=[]
for u,r in ratios:
    qc=qclasses(W,u,r)
    d=max(u.bit_length(),r.bit_length())-1
    assert u!=rev(r,d+1)
    cnt=Counter()
    for m in range(d,(n-1)//2+1):
        ng=n-2*m
        if ng<=d: continue
        ks=[K for K in range(1,1<<(ng-d)) if dil(oddpart(K),3) in qc]
        for f in range(1,1<<(m-d+1)):
            a,b=mul(f,u),mul(f,r)
            c,h=rev(b,m+1),rev(a,m+1)
            if not ((a|c)&1 and (b|h)&1): continue
            if max(a.bit_length(),c.bit_length())!=m+1: continue
            if max(b.bit_length(),h.bit_length())!=m+1: continue
            a,b,c,h=(dil(v,2) for v in (a,b,c,h))
            for K in ks:
                g0,g1=mul(K,u),rev(mul(K,r),ng)
                A=(mul(g0,a),mul(g1,a),mul(g0,c),mul(g1,c))
                B=(mul(g0,b),mul(g1,b),mul(g0,h),mul(g1,h))
                cnt["factor+Q"]+=1
                if any((v[0]|v[1]|v[2]|v[3])!=(1<<n)-1 for v in (A,B)): continue
                cnt["shadows"]+=1
                ep=tuple(sum(((row>>j)&1)<<i for i,row in enumerate(v))
                         for j in (0,n-1) for v in (A,B))
                if ep not in ends: continue
                cnt["ends"]+=1
                for p,q in pencils:
                    ap,bp=project(A,p,q),project(B,p,q)
                    if mul(ap,bp)&ODD: break
                else:
                    cnt["all projected squares"]+=1
                    live.append((u,r,m,f,K,A,B))
    print("ratio",(u,r),dict(cnt),flush=True)
print("remaining full outer mask pairs",len({(a,b) for *_,a,b in live}))
print("first remaining factorizations",live[:8])
```
