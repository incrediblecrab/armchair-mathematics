```python
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import prod
from operator import xor
from sympy import factorint

samples = [
    (0,1,2,31,53,55), (0,1,11,12,23,24), (0,2,24,26,53,55),
    (0,3,22,25,51,54), (0,1,3,13,53,54), (0,1,23,41,52,54),
    (0,1,2,12,53,55), (0,1,11,30,41,52)
]

def echelon(B,v):
    while v:
        t = v.bit_length()-1
        if t not in B:
            B[t]=v
            return True
        v ^= B[t]
    return False

def squareclass(x,p):
    assert x
    if not p:
        return int(x<0)
    k=0
    while x%p==0:
        k+=1
        x//=p
    if p==2:
        return (k%2)*4 + {1:0,3:3,5:2,7:1}[x%8]
    return (k%2)*2 + (pow(x%p,(p-1)//2,p)!=1)

def hilbert(a,b,p):
    if not p:
        return a&b
    if p==2:
        return ((a&1)*(b&1) + ((a>>1)&1)*(b>>2) + (a>>2)*((b>>1)&1))%2
    return ((a>>1)*(b>>1)*((p-1)//2) + (a>>1)*(b&1) + (a&1)*(b>>1))%2

def descent(S,verbose):
    L=prod(S[1:])
    e=tuple(-L//i for i in S[1:])
    G=[-1]+sorted({2}.union(*(factorint(abs(b-a)) for a,b in combinations(e,2))))
    w=len(G)
    H={}
    logs=[]
    for p in [0]+G[1:]:
        A={}; witnesses=[]; gens=[squareclass(z,p) for z in G]
        target=2 if not p else 6 if p==2 else 4
        def add(c,tag):
            assert reduce(xor,c)==0
            if not echelon(A,sum(int(z)<<(3*i) for i,z in enumerate(c))):
                return
            witnesses.append(tag)
            row=sum(hilbert(g,c[i]^c[-1],p)<<(w*i+j)
                    for i in range(4) for j,g in enumerate(gens))
            echelon(H,row)
        for j,r in enumerate(e):
            c=[squareclass(r-z,p) if r!=z else 0 for z in e]
            c[j]=reduce(xor,c)
            add(c,"W"+str(j))
        if p:
            for k in range(-2,32):
                if len(A)==target:
                    break
                for j,r in enumerate(e):
                    if len(A)==target:
                        break
                    for u in range(1,16 if p==2 else 2*p):
                        if not u%p:
                            continue
                        x=F(r)+F(p)**k*u
                        vals=[x-z for z in e]
                        if 0 in vals:
                            continue
                        c=[squareclass(v.numerator*v.denominator,p) for v in vals]
                        if reduce(xor,c)==0:
                            add(c,(j,k,u))
                        if len(A)==target:
                            break
        assert len(A)==target
        logs.append((p,len(A),len(H)))
        if verbose:
            print("  local basis:",p,witnesses)
    assert 4*w-len(H)==5
    return e,4*w,len(H),logs

def vp(x):
    if not x:
        return 10**6
    a,b=x.numerator,x.denominator
    v=0
    while a%7==0:
        a//=7;v+=1
    while b%7==0:
        b//=7;v-=1
    return v

def red(x,m):
    return int(x.numerator*pow(x.denominator,-1,m)%m)

def formal_log(S):
    # t=1/x, Y=t^3*y, with Y(0)=1 at infinity+. h is the
    # polynomial part of sqrt(f); the two residual zeros of y-h
    # have t-coordinates solving d0*t^2+d1*t+d2=0.
    c=[F(sum(prod(s) for s in combinations(S,k))) for k in range(7)]
    h=c[1]/2; j=(c[2]-h*h)/2; k=(c[3]-2*h*j)/2
    d2,d1,d0=c[4]-j*j-2*h*k,c[5]-2*j*k,c[6]-k*k
    assert vp(d0)==0 and min(vp(d1),vp(d2))>=1
    # 3*(infty- - infty+) is the sum of those two points minus
    # 2*infty+. Trace their integrals of dx/y, x*dx/y exactly,
    # reducing only at the end. S_n=t_1^n+t_2^n.
    # For n>=16, ceil(n/2)-v7(n)>=4, so the omitted tail is 0 mod 7^4.
    N=15; sums=[F(2),-d1/d0]
    for n in range(2,N+1):
        sums.append((-d1*sums[-1]-d2*sums[-2])/d0)
    # From 2*c(t)*b'(t)+c'(t)*b(t)=0, b(t)=1/Y(t).
    b=[F(1)]
    for n in range(1,N):
        b.append(-sum((2*n-i)*c[i]*b[n-i] for i in range(1,min(n,6)+1))/(2*n))
    A=-sum(b[n-2]*sums[n]/n for n in range(2,N+1))
    B=-sum(b[n-1]*sums[n]/n for n in range(1,N+1))
    assert min(vp(A),vp(B))==1 and vp(A)==1
    primitive=(red(B/7,343),red(-A/7,343))
    assert primitive[1]%7
    if S==samples[0]:
        print("  h coefficients after leading 1:",(h,j,k))
        print("  residual d2,d1,d0:",(d2,d1,d0))
    return (red(A,2401),red(B,2401)),primitive

for i,S in enumerate(samples):
    assert len({v%7 for v in S})==6
    e,columns,rank,log=descent(S,i==0)
    ell,omega=formal_log(S)
    print("S",S,"columns",columns,"constraint rank",rank,
          "log(3D) mod 2401",ell,"annihilator coefficients mod 343",omega,
          "infinity coefficient mod 7",omega[1]%7)
    if i==0:
        print("  odd-model roots:",e,"local dimension/rank checkpoints:",log)
```
