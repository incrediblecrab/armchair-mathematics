```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from collections import Counter
from math import gcd, isqrt, lcm
from time import monotonic
import sympy as sp
import numpy as np

# Normalize at hit B and put z=root(C)/root(B)>0. Every other hit i
# gives the even quadratic f_i=(C-B)((i-B)z^2+C-i), a rational square.
# If two f_i split, cross-pair their LINEAR factors, and multiply by the
# remaining f_j. The resulting quartic has rational branch points and
# hence a directly computable elliptic model over Q.
start=monotonic()
def sq(n):return n>=0 and isqrt(n)**2==n
def sqrat(v):return sq(v.numerator) and sq(v.denominator)
@lru_cache(None)
def fac(n):return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def sf(n):
    k=1 if n>0 else -1
    for p,e in fac(n):
        if e%2:k*=p
    return k
@lru_cache(None)
def ds(n):
    out=[1,-1]
    for p,e in fac(n):out += [v*p for v in out]
    return tuple(out)
def red(a,b):
    s=1
    for p,e in fac(b):
        while b%p**4==0 and a%(p*p)==0:
            s*=p;b//=p**4;a//=p*p
    return a,b,s
@lru_cache(None)
def qres(p,m):
    r=np.arange(m,dtype=np.int64)**2%m
    t=np.zeros(m,dtype=bool);t[r]=True;v=r[::p]
    return r*r%m,r,v*v%m,v,t
@lru_cache(None)
def image(a,b):
    ps={p for n in (b,a*a-4*b) for p,e in fac(n) if 2<p<=97}
    out=[]
    for D in ds(b):
        if D<0 and b>0 and (a<=0 or a*a<4*b):continue
        for p,m in [(2,256)]+[(p,p*p) for p in sorted(ps)]:
            u4,u2,v4,v2,s=qres(p,m)
            e,f,g=D%m,a%m,(b//D)%m
            if not (s[(e*u4+f*u2+g)%m].any() or s[(e+f*v2+g*v4)%m].any()):break
        else:out.append(D)
    return tuple(out)
@lru_cache(None)
def rankzero(a,b):
    for A,B in ((a,b),(-2*a,a*a-4*b)):
        roots={0}
        if sq(A*A-4*B):
            r=isqrt(A*A-4*B)
            roots.update((-A+s)//2 for s in (r,-r) if (s-A)%2==0)
        for h in roots:
            c,d,_=red(3*h+A,3*h*h+2*A*h+B)
            I=image(c,d)
            if len(I)>4:continue
            J=image(-2*c,c*c-4*d)
            if len(I)*len(J)<=4:return(c,d,I,J)
    return None

@lru_cache(None)
def torsion_x(a,b):
    two={F(0)}
    if sq(a*a-4*b):
        r=isqrt(a*a-4*b)
        two.update([F(-a+r,2),F(-a-r,2)])
    bound=0
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        if b*(a*a-4*b)%p==0:continue
        rr={j*j%p for j in range(1,p)}
        cnt=1
        for x in range(p):
            y=x*(x*x+a*x+b)%p
            cnt+=1 if y==0 else 2 if y in rr else 0
        bound=gcd(bound,cnt)
        if bound==len(two)+1:return two
    # Nagell-Lutz in the integral short model: 9x and 9x(2P)
    # are integers whenever finite, whence 9x divides (81b)^2.
    divis=[1]
    for p,e in fac(81*b):divis=[h*p**j for h in divis for j in range(2*e+1)]
    for h in divis:
        for K in (h,-h):
            if sq(K*(K*K+9*a*K+81*b)):two.add(F(K,9))
    return two

def setups(S):
    for B,C in combinations(S,2):
        split=[]
        for i in S:
            if i in (B,C):continue
            z=F(i-C,i-B)
            if sqrat(z):split.append((i,F(isqrt(z.numerator),isqrt(z.denominator))))
        for (i,e),(j,f) in combinations(split,2):
            k=next(n for n in S if n not in (B,C,i,j))
            yield B,C,i,e,j,f,k

mods=[(2,128),(3,81),(5,25),(7,49)]+[(p,p) for p in (11,13,17,19,23,29,31,37,41)]
@lru_cache(None)
def mask(P,D,p,m):
    a,b,c=P
    R={z*z%m for z in range(m)}
    L=[a*x*x+b*x+c for x in range(m)]+[a+b*x+c*x*x for x in range(0,m,p)]
    return sum(1<<j for j,z in enumerate(L) if D*z%m in R)

def crossform(e,f):
    a,b=e.denominator,e.numerator
    c,d=f.denominator,f.numerator
    return (a*c,-(a*d+b*c),b*d)
def test_setup(S,setup):
    B,C,i,e,j,f,k=setup
    ki,kj=(C-B)*(i-B),(C-B)*(j-B)
    supp=2*ki*kj*e.denominator*e.numerator*f.denominator*f.numerator
    A,V=(C-B)*(k-B),(C-B)*(C-k)
    pairs=[(e,f,1),(-e,f,ki),(e,-f,kj),(-e,-f,ki*kj)]
    ff=[crossform(v,w) for v,w,_ in pairs]
    branches=[]
    for D in ds(supp):
        for p,m in mods:
            local=mask((A,0,V),1,p,m)
            for P,(_,_,h) in zip(ff,pairs):
                local &= mask(P,sf(D*h),p,m)
            if not local:break
        else:branches.append(D)
    unresolved=[]; slopes=set(); details=[]
    for D in branches:
        for v,w,h in pairs:
            # Write Z=L*z, E=L*v, G=L*w. Then
            # K*(Z-E)*(Z-G)*(A*Z^2+L^2*V) must be a square.
            # The leading factors of the two integer linears matter.
            K=sf(D*h*v.denominator*w.denominator)
            L=lcm(v.denominator,w.denominator);E=int(L*v);G=int(L*w)
            H=L*L*V
            c2=K*(A*E*E+H); c1=-2*K*(A*E*G+H); c0=K*(A*G*G+H)
            a,b,s=red(c1,c0*c2)
            assert b and a*a!=4*b
            cert=rankzero(a,b)
            if cert is None:continue
            zs={v,w}
            for x in torsion_x(a,b):
                u=x*s*s/c2
                if u!=1:zs.add((u*E-G)/((u-1)*L))
            for z in zs:
                if z<=0 or z==1:continue
                t=(z*z-1)/(C-B)
                if 1-B*t<=0:continue
                t=t/(1-B*t)
                if all(1+d*t>0 and sqrat(1+d*t) for d in S):slopes.add(t)
            details.append((D,str(v),str(w),K,a,b,cert,sorted(map(str,zs))))
            break
        else:unresolved.append(D)
    return (len(unresolved),len(branches)),unresolved,slopes,details

qbits=int("7a4c80d60a14d84e8a061083d1f025f3ec1138ec7c0058064884329a2e19680e2c98b85e2cf5e2b1046f982b231e0a3aa6eaaf4a9878f55d59f74da39febf",16)
qbits|=int("80000000001000000000000000400000000000000000000000000000000000000000000040000000000000000000000000",16)
four=set();j=0
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        if gcd(b,c,d)!=1:continue
        A,B=b*(d-c),c*(d-b);u=(d-b-c)**2
        if u:
            n=(u*u-16*A*B)**2
            den=16*u*(u+4*A)*(u+4*B)
            if n and 4*n!=u*den:continue
        if qbits>>j&1:four.add((b,c,d))
        j+=1
assert j==499 and len(four)==235
def known(S):
    for T in combinations(S,4):
        h=T[0];g=gcd(*(i-h for i in T[1:]))
        if tuple((i-h)//g for i in T[1:]) in four:return True
    return False
old={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
     (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18)}
targets=[]
for r in combinations(range(1,19),4):
    S=(0,)+r
    if gcd(*r)!=1 or S>tuple(S[-1]-v for v in S[::-1]) or S in old or known(S):continue
    L=list(setups(S))
    if L:targets.append((S,L))
print("Previously unresolved primitive reflection classes with a split-linear pairing:",len(targets),flush=True)
stats=Counter();complete={};first=True
for S,L in sorted(targets,key=lambda t:(t[0][-1],t[0])):
    best=None
    for setup in L:
        tr=test_setup(S,setup)
        if best is None or tr[0]<best[0]:best=tr
        if not tr[1]:break
    score,unres,ts,details=best
    stats[score]+=1
    if not unres:
        complete[S]=ts
        print("COMPLETE",S,"signed slopes at index zero",sorted(map(str,ts)),flush=True)
        if first:
            print("Example branch certificates (D,e,f,K,a,b,(descent a,b,I,J),finite z superset)",details)
            first=False
    if monotonic()-start>235:
        print("Time stop");break
print("Best (unresolved,all) twists, number of classes:",sorted(stats.items()))
placements=0;best=None
for S,ts in complete.items():
    for t in ts:
        for g in range(1,56//S[-1]+1):
            n,d=(t/g).as_integer_ratio()
            for h in range(57-g*S[-1]):
                a,q=d*d-h*n*d,n*d
                hits=tuple(i for i in range(57) if sq(a+q*i))
                assert all(h+g*v in hits for v in S)
                placements+=1
                obj=(len(hits),S,str(t),g,h,a,q,hits)
                if best is None or obj>best:best=obj
print("Complete new classes",len(complete),"nonconstant placements scored",placements,"best",best)
```
