```python
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt, prod
from collections import Counter
from sympy import factorint

H = 10**80

def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z and y==-w: return None
    m=(3*x*x+240*x+2700)/(2*y) if x==z else (w-y)/(z-x)
    u=m*m-120-x-z
    return u,m*(x-u)-y

def multiples(x,y):
    P=F(x),F(y)
    r={0:None}
    for i in range(1,9):
        R=add(r[i-1],P)
        r[i]=R
        r[-i]=(R[0],-R[1])
    return r.values()

pairs={}
for A in multiples(60,900):
    for B in multiples(270,5400):
        S=add(A,B)
        for P in (S,add(S,(F(0),F(0)))):
            if not P: continue
            x,y=P
            if x*x<=2700 or y<=0: continue
            r=(x*x-2700)/y
            b,c=r.numerator,r.denominator
            if max(b,c)<=H:
                assert all(isqrt(b*b+i*c*c)**2==b*b+i*c*c for i in (120,360))
                pairs[b,c]=P
assert len(pairs)==106

@cache
def factors(n):
    f={int(p):int(e) for p,e in factorint(n).items()}
    assert prod(p**e for p,e in f.items())==n
    assert all(certprime(p) for p in f)
    return f

@cache
def certprime(p):
    if p==2: return True
    if p<2 or p%2==0: return False
    # Lucas primality criterion with a possibly different witness per prime
    # power: the witnesses force p-1 to divide the unit group exponent.
    for l in factors(p-1):
        a=2
        while pow(a,p-1,p)!=1 or gcd(pow(a,(p-1)//l,p)-1,p)!=1:
            a+=1
            if a==p: return False
    return True

def split_D(b,c,P):
    # Avoid a blind 160-digit factorization. Writing x=U/V²,
    # (x²-2700)²-y²=(x-60)(x-45)(x+54)(x+50).
    # At good primes the denominators of x(P±S) further split each
    # factor x-x(S). Only use these identities as gcd hints; verify
    # the complete factorization by multiplication and primality proofs.
    x,y=P
    U,V2=x.numerator,x.denominator
    parts=[abs(b-c),b+c]
    for s,t in [(60,900),(45,675),(-54,216),(-50,200)]:
        hints=[abs(U-s*V2)]
        for sign in (-1,1):
            R=add(P,(F(s),F(sign*t)))
            if R: hints.append(isqrt(R[0].denominator))
        for h in hints:
            new=[]
            for n in parts:
                g=gcd(h,n)
                new.extend(z for z in (g,n//g) if z>1)
            parts=new
    f=Counter()
    for n in parts: f.update(factors(n))
    assert prod(p**e for p,e in f.items())==abs(b*b-c*c)
    return f

jobs=[]
for (b,c),P in sorted(pairs.items(),key=lambda z:max(z[0])):
    if b==c: continue
    f=split_D(b,c,P)
    sides=[[],[]]; sizes=[1,1]
    for p,e in sorted(f.items(),key=lambda z:-z[1]):
        i=int(sizes[0]>sizes[1])
        sides[i].append((p,e))
        sizes[i]*=e+1
    if sizes[0]>sizes[1]:
        sizes.reverse(); sides.reverse()
    jobs.append((sizes[0],sizes[1],b,c,sides))
print("nonseed factorizations certified:",len(jobs),
      "largest divisor count:", max(l*r for l,r,*_ in jobs),
      "largest smaller half:",max(j[0] for j in jobs),
      "sum of half sizes:",sum(l+r for l,r,*_ in jobs),flush=True)

# For the lower anchor, v=t+z>0 divides |D|, t-z=D/v, z=c(30k-1).
# Hence v²=b² mod c. Join divisor halves by this congruence rather
# than enumerate every divisor. There is NO upper bound on k here.
def divisors_of(fs):
    a=[1]
    for p,e in fs:
        a=[v*p**i for i in range(e+1) for v in a]
    return a

def right_divisors(fs,c,b):
    rows=[[(p**i,pow(p,-2*i,c)) for i in range(e+1)] for p,e in fs]
    def walk(i,v,r):
        if i==len(rows):
            yield v,r
        else:
            for w,s in rows[i]:
                yield from walk(i+1,v*w,r*s%c)
    return walk(0,1,b*b%c)

lower=[]; both=[]; skipped=[]
for l,r,b,c,(left,right) in sorted(jobs):
    if l>350000 or r>1000000:
        skipped.append((b,c,l,r))
        continue
    D=b*b-c*c
    table={}
    for v in divisors_of(left):
        table.setdefault(v*v%c,[]).append(v)
    for w,key in right_divisors(right,c,b):
        for v0 in table.get(key,()):
            v=v0*w
            u=D//v
            k,rem=divmod(v-u+2*c,60*c)
            if rem or k<3 or v+u<=0: continue
            L=b*b+c*c*((30*k-1)**2-1)
            T=b*b+c*c*((30*k+1)**2-1)
            t=isqrt(L); R=isqrt(T)
            assert t*t==L and t*2==v+u
            lower.append((b,c,k,t,T-R*R,(R+1)**2-T))
            if R*R==T: both.append((b,c,k))
print("nonseed pairs exhausted for ALL k:",len(jobs)-len(skipped))
print("lower hits (b,c,k,root,upper gaps):",sorted(lower))
print("five-anchor hits:",both)
print("remaining jobs (b,c,left size,right size):",skipped)
```
