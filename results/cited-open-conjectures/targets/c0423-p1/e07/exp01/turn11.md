```python
from fractions import Fraction
from math import gcd, isqrt, prod
import numpy as np
from sympy import factorint, primerange, sqrt_mod

# Extend the strict signed inequality past turn 10. A positive slice proves
# 4d > -r3; compute the actual signed deficit on every target evading w<=96.
lo0, end, block = 200_000_001, 1_000_000_000, 4_000_000
Tmax = 20*end+2
primes = list(primerange(2, isqrt(Tmax+15)+1))
sieve = []
for p in primes:
    if p % 4 == 3:
        q, sign = p, 1
        while q <= Tmax+15:
            sieve.append((p*p, q, -pow(10,-1,q) % q, -17*pow(20,-1,q) % q, sign))
            q *= p
            sign = -sign

def shift(w):
    a = w//2
    return 5*a*(a+1)+2 if w%2 else 5*a*a

def two_arrays(start, end):
    size = end-start+1
    x,y = np.zeros((2,size),dtype=np.int8)
    for p2,q,r,s,sign in sieve:
        if p2 > 20*end+17:
            break
        if q <= 10*end+1:
            x[(r-start)%q::q] += sign
        if q <= 20*end+17:
            y[(s-start)%q::q] += sign
    # For 10j+1 with j even, and for 20j+17, the odd part is 1 mod 4.
    # An obstruction then has at least two distinct odd-valuation primes
    # that are 3 mod 4, one no larger than the tested square-root limit.
    x[(1-start)%2::2] = 1
    return x==0, y==0

def r2(k):
    if k <= 0:
        return int(k==0)
    fac = factorint(k)
    if any(p%4==3 and e%2 for p,e in fac.items()):
        return 0
    return 4*prod(e+1 for p,e in fac.items() if p%4==1)

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def unpack(x,size):
    return np.flatnonzero(np.unpackbits(
        np.frombuffer(x.to_bytes((size+7)//8,"little"),dtype=np.uint8),
        bitorder="little",count=size))

rare = []
totals = {w:0 for w in (32,64,96,128)}
for group in range(4):
    begin = lo0+group*200_000_000
    finish = begin+199_999_999
    failures = dict.fromkeys(totals,0)
    for lo in range(begin,finish+1,block):
        hi = min(finish,lo+block-1)
        size = hi-lo+1
        start = lo-shift(128)
        a,b = two_arrays(start,hi)
        for j in (0,1,len(a)//2,len(a)-1):
            assert bool(a[j]) == bool(r2(20*(start+j)+2))
            assert bool(b[j]) == bool(r2(20*(start+j)+17))
        aa,bb = pack(a),pack(b)
        missing = (1<<size)-1
        for w in range(33):
            missing &= ~((bb if w%2 else aa) >> (lo-start-shift(w)))
        ii = unpack(missing,size)
        failures[32] += len(ii)
        for w in range(33,129):
            ii = ii[~(b if w%2 else a)[lo-start-shift(w)+ii]]
            if w in failures:
                failures[w] += len(ii)
            if w==96:
                rare.extend(lo+int(i) for i in ii)
    for w in totals:
        totals[w] += failures[w]
    print("inclusive n band, prefix failures at 32,64,96,128:",
          begin,finish,list(failures.values()),flush=True)
print("totals:",totals,flush=True)
assert len(rare)==totals[96]

# Independent polynomial factor sieve for every actual slice t-v^2,
# including v not divisible by five. All these differences are positive.
def counts(t):
    L = isqrt(t)
    rem = [(t-v*v) if v%2 else (t-v*v)//2 for v in range(L+1)]
    a = [4]*(L+1)
    for p in primes:
        if p==2:
            continue
        if p>L:
            break
        roots = sqrt_mod(t%p,p,all_roots=True)
        for r in roots:
            for v in range(r,L+1,p):
                if not a[v]:
                    continue
                m = rem[v]//p
                e = 1
                while m%p==0:
                    m //= p
                    e += 1
                rem[v] = m
                if p%4==1:
                    a[v] *= e+1
                elif e%2:
                    a[v] = 0
    for v,m in enumerate(rem):
        if a[v] and m!=1:
            a[v] *= 2 if m%4==1 else 0
    R = 2*sum(a)-a[0]
    f = 2*sum(a[::5])-a[0]
    g,r = divmod(R-f,4)
    d = f-g
    assert not r and R > 0 and R%12==0 and 5*f==R+4*d
    w = next((v//5 for v in range(0,L+1,5) if a[v]),None)
    return w,f,g,R,d

def witness(t,w):
    k = t-25*w*w
    for u0 in range(1,isqrt(k)+1,2):
        v0 = isqrt(k-u0*u0)
        if v0*v0 != k-u0*u0:
            continue
        u = u0 if u0%5==1 else -u0
        v = v0 if v0%5==1 else -v0
        x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
        assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == (t-2)//20
        return x,y,z
    raise AssertionError("positive slice without a witness")

rows = []
misses = []
for n in rare:
    t = 20*n+2
    w,f,g,R,d = counts(t)
    if not f:
        cert = [(j,next((p,e) for p,e in factorint(t-25*j*j).items()
                        if p%4==3 and e%2)) for j in range(isqrt(t)//5+1)]
        print("EQUALITY: n,t,full slice certificate:",n,t,cert,flush=True)
        misses.append(n)
        continue
    assert w>96
    rows.append((w,Fraction(-4*d,R),n,f,g,R,d))
print("rare targets, exact zeros:",len(rare),misses)
if rows:
    for label,row in [("largest least w",max(rows)),
                      ("largest signed deficit on rare targets",max(rows,key=lambda a:a[1]))]:
        w,S,n,f,g,R,d = row
        print(label,"n,t,factor(10n+1),w,P witness,rf,rg,r3,d,S:",
              n,20*n+2,factorint(10*n+1),w,witness(20*n+2,w),f,g,R,d,S)
    assert sum(w>128 for w,*_ in rows)+len(misses)==totals[128]
```
