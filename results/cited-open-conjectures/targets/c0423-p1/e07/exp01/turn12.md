```python
from collections import Counter
from fractions import Fraction
from math import isqrt
import numpy as np
from sympy import factorint, primerange, sqrt_mod

# Locate the unique n <= 10^9 that escaped w <= 96, and measure the
# actual signed theta deficit on every w <= 64 escape in its band.
lo, hi = 100_100_001, 200_000_000
T = 20*hi+2
primes = list(primerange(2, isqrt(T+15)+1))
sieve = []
for p in primes:
    if p % 4 == 3:
        q, sign = p, 1
        while q <= T+15:
            sieve.append((p*p, q, -pow(10,-1,q) % q, -17*pow(20,-1,q) % q, sign))
            q *= p
            sign = -sign

def shift(w):
    a = w//2
    return 5*a*(a+1)+2 if w%2 else 5*a*a

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

rare = []
for first in range(lo,hi+1,2_000_000):
    last = min(hi,first+1_999_999)
    start = first-shift(64)
    size = last-first+1
    a,b = np.zeros((2,last-start+1),dtype=np.int8)
    for p2,q,r,s,sign in sieve:
        if p2 > 20*last+17:
            break
        if q <= 10*last+1:
            a[(r-start)%q::q] += sign
        if q <= 20*last+17:
            b[(s-start)%q::q] += sign
    a[(1-start)%2::2] = 1
    even,odd = pack(a==0),pack(b==0)
    missing = (1<<size)-1
    for w in range(65):
        missing &= ~((odd if w%2 else even) >> (first-start-shift(w)))
    while missing:
        bit = missing & -missing
        rare.append(first+bit.bit_length()-1)
        missing -= bit
print("full-slice theta evaluations required:",len(rare),flush=True)
assert len(rare)==79

root_data = []
for p in primes[1:]:
    q,s = p-1,0
    while q%2==0:
        q//=2
        s+=1
    c = 0
    if s>1:
        z = 2
        while pow(z,(p-1)//2,p)==1:
            z+=1
        c = pow(z,q,p)
    root_data.append((p,q,s,c))

def root(a,p,q,s,c):
    if a==0:
        return 0
    if s==1:
        x = pow(a,(p+1)//4,p)
        return x if x*x%p==a else None
    b = pow(a,q,p)
    x = pow(a,(q+1)//2,p)
    while b!=1:
        v = b
        for i in range(1,s):
            v = v*v%p
            if v==1:
                break
        else:
            return None
        g = pow(c,1<<(s-i-1),p)
        x = x*g%p
        c = g*g%p
        b = b*c%p
        s = i
    return x

def theta(t):
    L = isqrt(t)
    rem = [(t-v*v) if v%2 else (t-v*v)//2 for v in range(L+1)]
    a = [4]*(L+1)
    for p,q,s,c in root_data:
        if p>L:
            break
        r = root(t%p,p,q,s,c)
        if r is None:
            continue
        for z in ((r,p-r) if r else (0,)):
            for v in range(z,L+1,p):
                if not a[v]:
                    continue
                m = rem[v]//p
                e = 1
                while m%p==0:
                    m//=p
                    e+=1
                rem[v] = m
                if p%4==1:
                    a[v] *= e+1
                elif e%2:
                    a[v] = 0
    for v,m in enumerate(rem):
        if a[v] and m!=1:
            a[v] *= 2 if m%4==1 else 0
    C = [2*sum(a[j::5])-(a[0] if j==0 else 0) for j in range(5)]
    # Direct g count, not obtained by subtracting f from r3.
    # For v=0 mod 5 the two other residues are independently +/-1:
    # half the pairs have u+y=-2v. For v=+/-2 the pair is (+/-2,+/-2):
    # exactly one sign pattern in four works. For v=+/-1 none works.
    assert C[0]%2==0 and (C[2]+C[3])%4==0
    f,g,R = C[0],C[0]//2+(C[2]+C[3])//4,sum(C)
    d = f-g
    assert 5*f==R+4*d and R%12==0
    w = next((v//5 for v in range(0,L+1,5) if a[v]),None)
    return w,f,g,R,d

def blockers(t,stop):
    out = []
    for j in range(stop):
        q,e = min((int(p),e) for p,e in factorint(t-25*j*j).items()
                  if p%4==3 and e%2)
        out.append((j,q,e))
    return out

assert theta(22)==(None,0,6,24,-6)
rows = []
for n in rare:
    t = 20*n+2
    w,f,g,R,d = theta(t)
    if w is None:
        print("COUNTEREXAMPLE:",n,t,blockers(t,isqrt(t)//5+1),flush=True)
    else:
        assert w>64
        rows.append((w,Fraction(-4*d,R),n,f,g,R,d))
print("represented, negative/zero/positive d:",len(rows),
      [sum((d>0)-(d<0)==s for *_,d in rows) for s in (-1,0,1)])
print("least successful w histogram:",sorted(Counter(r[0] for r in rows).items()))

def independent_H(t):
    # All reduced [A,2b,C], including imprimitive ones if t is not
    # squarefree. No exceptional -3 or -4 weights occur for t=2 mod 4.
    H = 0
    for A in range(1,isqrt(4*t//3)+1):
        for b in sqrt_mod(-t,A,all_roots=True):
            b = b-A if 2*b>A else b
            C = (t+b*b)//A
            H += int(C>A or (C==A and b>=0))
    return H

def witness(t,w):
    k = t-25*w*w
    for u0 in range(1,isqrt(k)+1,2):
        v0 = isqrt(k-u0*u0)
        if k-u0*u0!=v0*v0:
            continue
        u = u0 if u0%5==1 else -u0
        v = v0 if v0%5==1 else -v0
        x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
        assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2==(t-2)//20
        return x,y,z
    raise AssertionError("positive slice with no original witness")

if rows:
    record = max(rows)
    for label,row in [("largest least w",record),
                      ("closest signed deficit",max(rows,key=lambda r:r[1]))]:
        w,S,n,f,g,R,d = row
        t = 20*n+2
        H = independent_H(t)
        assert 12*H==R
        print(label,"n,t,factor(10n+1),w,P witness,rf,rg,r3,H,d,S:",
              n,t,factorint(10*n+1),w,witness(t,w),f,g,R,H,d,S,flush=True)
    w,_,n,*_ = record
    cert = blockers(20*n+2,w)
    print("record prefix: blocker for each w=0 through",w-1,
          "in order (prime,odd valuation):",[(p,e) for _,p,e in cert])
```
