```python
import math, itertools
from functools import lru_cache

def affine_flags(q,m):
    a=q**4
    b=q**3*(q**3+q*q+q+1)
    c=q*q*(q*q+1)*(q*q+q+1)
    u=math.comb(m,2); v=math.comb(m,3)
    return {0:1,1:a+m,2:b+a*m+u,4:c+a*u+v,
            3:q*b+2*a*m+2*u,
            5:q*q*c+m*q*q*(q*q+1)+3*a*u+3*v,
            6:(q*q+q)*c+m*q**4*(q*q+1)+3*a*u+3*v,
            7:q*(q*q+q)*c+2*m*q**4*(q*q+1)+6*a*u+6*v}

def flag_h(alpha):
    r=(len(alpha)-1).bit_length()
    b=[alpha[s] for s in range(1<<r)]
    for j in range(r):
        for s in range(1<<r):
            if s>>j&1: b[s]-=b[s^(1<<j)]
    return b

def gamma(beta,r):
    g=[0]*((r-1)//2+1)
    for s in range(1<<max(r-2,0)):
        if not s&(s<<1):
            g[s.bit_count()]+=beta[((1<<(r-1))-1)^s]
    return g

@lru_cache(None)
def gaussian(n,k,q):
    if k<0 or k>n:return 0
    k=min(k,n-k); a=b=1
    for i in range(k):
        a*=q**(n-i)-1; b*=q**(k-i)-1
    return a//b

def projective_alpha(q,N):
    @lru_cache(None)
    def amb(d,n,mask):
        if not mask:return 1
        s=mask.bit_length()
        return sum(gaussian(d,a,q)*math.comb(n,s-a)*amb(a,s-a,mask^(1<<(s-1)))
                   for a in range(min(d,s)+1) if 0<=s-a<=n)
    blocks=q**6*math.comb(N,4)
    return {s:amb(6,N,s)+(blocks*(amb(3,4,s^32)-amb(3,4,s)) if s&32 else 0)
            for s in range(64)}

def disc(g):
    a,b,c,d=(g+[0]*4)[:4]
    return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d

def wz(alpha,r,m):
    return sum((-1)**(r+s.bit_count()+1)*v*math.comb(m+s.bit_count(),s.bit_count()+1)
               for s,v in alpha.items())

hits=0
for q in (2,3,4,5,7,8,11,17,31,47,81,97,149,256,512,1024,10007):
    for N in sorted({4,min(q**3,13),max(4,q),max(4,q*q),q**3//2,q**3}):
        if not 4<=N<=q**3:continue
        a=projective_alpha(q,N); g=gamma(flag_h(a),7); D=disc(g)
        if D<0:
            print("EXACT DUAL COUNTEREXAMPLE C",q,N,"gamma",g,"discriminant",D)
            hits+=1
        w=[wz(a,7,m) for m in range(1,41)]
        for j in range(1,len(w)-1):
            if w[j]**2<w[j-1]*w[j+1]:
                print("NEGATIVE-ZETA FAILURE C",q,N,j+1,w[j-1:j+2]); hits+=1
for q in (3,7,17,47,97,512,10007):
    for m in sorted({0,1,(q*q+1)//2,q*q+q+1}):
        a=affine_flags(q,m); w=[wz(a,4,j) for j in range(1,101)]
        for j in range(1,len(w)-1):
            if w[j]**2<w[j-1]*w[j+1]:
                print("NEGATIVE-ZETA FAILURE AFFINE",q,m,j+1,w[j-1:j+2]); hits+=1
print("Total hits:",hits)
a=projective_alpha(2,8)
print("C(2,8) flag-h:",flag_h(a))
print("C(2,8) dual gamma:",gamma(flag_h(a),7))
```

