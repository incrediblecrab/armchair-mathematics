```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd
from time import monotonic
from sympy import isprime, prevprime, primerange

# Test the complementary towers 2h+1=p^a. For B(r)=C(2h,h-r)/C(2h,h),
# factor i of B(r) is (p^a-(2i-1))/(p^a+(2i-1)).
# If 2r-1 < p^(a-b+1), every factor is -1 modulo p^b after cancelling
# its p-part. Hence B(r)=(-1)^r mod p^b throughout this band.
# Signed sums of <=4 such residues cannot be 1/2 when p^b>9.
for p in (3,5,7,11,13,17,19):
    for a in range(1,8):
        if p**a>3000:
            break
        h=(p**a-1)//2
        for b in range(1,a+1):
            L=p**b
            for r in range(1,min(h,(p**(a-b+1))//2,40)+1):
                u,v=comb(h,r),comb(h+r,r)
                g=gcd(u,v)
                assert ((u//g)-(-1)**r*(v//g))%L==0 and gcd(v//g,p)==1
print("For p>=11 take b=1: the obstruction covers every r<=h, every exponent.",
      flush=True)

def threshold(g):
    # Return H=2^bits above which every minimal signature has R<h/g.
    for bits in range(24,240):
        cost=Fraction()
        ee=[]
        for _ in range(4):
            rhs=cost+Fraction(3,1<<bits)
            if rhs>=1:
                break
            e=0
            while Fraction(1,1<<(2*e+2))>rhs:
                e+=1
            ee.append(e)
            cost+=Fraction((3*((1<<e)+1)-1).bit_length(),1<<e)
        if len(ee)==4 and (1<<min(ee))>=g:
            return bits,ee
    raise AssertionError(g)

# Use probable-prime routines only to propose large candidates. Verify
# each with Pocklington, skipping candidates without an easy certificate.
trial=list(map(int,primerange(2,5000)))

@lru_cache(maxsize=16384)
def proved(n):
    if n<2**64:
        return bool(isprime(n))
    if not isprime(n):
        return False
    r=n-1
    fs={}
    for q in trial:
        if r%q==0:
            e=0
            while r%q==0:
                e+=1
                r//=q
            fs[q]=e
    if r>1 and proved(r):
        fs[r]=1
    good=1
    for q in sorted(fs,reverse=True):
        if any(pow(w,n-1,n)==1 and gcd(pow(w,(n-1)//q,n)-1,n)==1
               for w in range(2,80)):
            good*=q**fs[q]
            if good*good>n:
                assert (n-1)%good==0
                return True
    return False

@lru_cache(maxsize=2048)
def local(t):
    z=[1]
    for i in range(t):
        z.append(z[-1]*(2*t-i)//(i+1))
    return z[::-1]

def bridge(h):
    # The verified left-edge exclusion (turn 9) and the two-visible-site
    # bound (turn 10) reduce this to an exact two-sum at aligned offsets.
    # Only use primes satisfying both hypotheses explicitly.
    mod,target=1,0
    v=[]
    q=h+1
    for used in range(1,9):
        while True:
            q=int(prevprime(q))
            T=h-q
            if 200*T>h or 200*T*T>h+1:
                return 0
            if proved(q):
                break
        a=local(T)
        v.extend([0]*(T-len(v)))
        inv=pow(mod,-1,q)
        v=[x+mod*((y-x)*inv%q) for x,y in zip(v,a[1:])]
        target+=mod*((a[0]*pow(2,-1,q)-target)*inv%q)
        mod*=q
        z={0,*v,*((-x)%mod for x in v)}
        if not any((target-x)%mod in z for x in z):
            return used
    return 0

start=monotonic()
for p in (3,5,7):
    b=1
    while p**b<=9:
        b+=1
    g=p**(b-1)
    bits,ee=threshold(g)
    a=1
    bridge_exponents=[]
    while (p**a-1)//2 < 1<<bits:
        if (p**a-1)//2>40_000_000:
            bridge_exponents.append(a)
        a+=1
    stats=Counter()
    unresolved=[]
    for e in bridge_exponents:
        if monotonic()-start>235:
            unresolved.append((e,"untested"))
            continue
        k=bridge((p**e-1)//2)
        stats[k]+=1
        if not k:
            unresolved.append((e,"no certificate"))
    print("p,b,g:",(p,b,g),"h threshold bits:",bits,"barriers:",ee,
          "first asymptotic exponent:",a,
          "bridge exponent range:",(min(bridge_exponents),max(bridge_exponents)),
          "certificates by prime count:",dict(stats),"unresolved:",unresolved,
          "seconds:",round(monotonic()-start,1),flush=True)
```
