```python
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from sympy import factorint
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

def dot(u,v):
    return sum(i*j for i,j in zip(u,v))

def add(u,t,v):
    return tuple(i+t*j for i,j in zip(u,v))

def eg(a,b):
    if b == 0:
        return a,1,0
    g,r,s = eg(b,a%b)
    return g,s,r-a//b*s

def form(a):
    i,j,k = a
    g,r,s = eg(j,k)
    u,v = (0,k//g,-j//g),(g,-i*r,-i*s)
    if sum(u)%2:
        if sum(v)%2:
            v = add(v,-1,u)
        u = add(u,1,u)
    elif sum(v)%2:
        v = add(v,1,v)
    while True:
        if dot(v,v)<dot(u,u):
            u,v = v,u
        H,B = dot(u,u),dot(u,v)
        if abs(2*B)<=H:
            return H//2,abs(B),dot(v,v)//2
        v = add(v,-((2*B+H)//(2*H)),u)

forms = {form(a) for a in combinations_with_replacement(range(23),3)
         if gcd(*a)==1 and dot(a,a)<=500
         and all((a[0]+s*a[1]+t*a[2])%5 for s,t in product((-1,1),repeat=2))}
assert len(forms)==342

def chi(x,q):
    z = pow(x%q,(q-1)//2,q)
    return 0 if z==0 else 1 if z==1 else -1

@cache
def factors(d):
    return factorint(d)

def data(Q):
    a,b,c = Q
    d = 4*a*c-b*b
    r8 = {(a*x*x+b*x*y+c*y*y)%8 for x in range(8) for y in range(8)}
    return d,r8,[(q,k,a if a%q else c) for q,k in factors(d).items() if q!=2]

dataQ = {Q:data(Q) for Q in sorted(forms)}
primes = sorted({3,5,7}|{q for _,_,lst in dataQ.values() for q,k,e in lst})
var = {q:i for i,q in enumerate(primes,1)}

# Can a single progression of generic primes p force m=h*p off ALL
# 342 plane forms, using only necessary local conditions? Find a compact
# certificate: p has the characters of -1 except at the indicated primes.
def requirements(h,r8):
    rules = {}
    for Q,(d,allowed,odd) in dataQ.items():
        if h*r8%8 not in allowed:
            continue
        if any(chi(-d,q)==-1 for q in (3,7) if h%q==0 and d%q):
            continue
        rr = {}
        for q,k,e in odd:
            if h%q:
                rr[q] = chi(e*h,q)
            elif k==1:
                rr[q] = chi(e*(d//q)*(h//q),q)
            else:
                break
        else:
            assert all(s in (-1,1) for s in rr.values())
            rules[Q] = rr
    return rules

print("Odd primes in the CRT (including 3,5,7):",primes)
for h in (1,3,7,21):
    fixed = {5:chi(h,5)}
    if h%3:
        fixed[3] = -chi(h,3)
    if h%7:
        fixed[7] = chi(h,7)
    for r8 in (7,3,5,1):
        rules = requirements(h,r8)
        f = WCNF()
        for q,s in fixed.items():
            f.append([s*var[q]])
        for rr in rules.values():
            f.append([-s*var[q] for q,s in rr.items()])
        for q in primes:
            f.append([chi(-1,q)*var[q]],weight=1)
        with RC2(f) as opt:
            model = opt.compute()
        if model is None:
            print("h,p mod 8:",h,r8,"no all-plane obstruction from these local tests")
            continue
        model = set(model)
        signs = {q:1 if var[q] in model else -1 for q in primes}
        assert all(signs[q]==s for q,s in fixed.items())
        assert not any(all(signs[q]==s for q,s in rr.items()) for rr in rules.values())
        flips = [q for q in primes if signs[q]!=chi(-1,q)]
        print("h,p mod 8:",h,r8,"all 342 excluded; signs flipped relative to (-1/q):",flips)
        break

# Finish the exact finite-window check on EVERY target uncovered by the
# bounded planes, rather than only the first one in each branch.
def mark(Q,n0,n1,flags):
    a,b,c = Q
    d = 4*a*c-b*b
    lo,hi = 4*a*(10*n0+1),4*a*(10*n1+1)
    step = 20*a
    offsets = []
    for y in range(step):
        os = set()
        for x in range(10):
            if (a*x*x+b*x*y+c*y*y)%10==1:
                t = (2*a*x+b*y)%step
                os.update((t,(-t)%step))
        offsets.append(tuple(os))
    for y in range(isqrt(hi//d)+1):
        dy = d*y*y
        low = isqrt(lo-dy-1)+1 if dy<lo else 0
        high = isqrt(hi-dy)
        for t in offsets[y%step]:
            for T in range(low+(t-low)%step,high+1,step):
                flags[(T*T+dy-4*a)//(40*a)-n0]=1

def explicit(n):
    t = 20*n+2
    for w in range(isqrt(t)//5+1):
        z = t-25*w*w
        bound = isqrt(z)
        for u in range(-bound+(1+bound)%10,bound+1,10):
            rem = z-u*u
            v = isqrt(rem)
            if v*v!=rem:
                continue
            if v%5!=1:
                v = -v
            X,Y,Z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
            assert X*(5*X+1)+Y*(5*Y+1)//2+Z*(5*Z+1)//2==n
            return w,(u,v,w),(X,Y,Z)

from sympy import primerange
for n0,n1,branches,expected in [(2,100000,(1,2),2),
                               (1000001,1100000,(1,),24),
                               (100000001,100100000,(2,),45)]:
    L = n1-n0+1
    flags = bytearray(L)
    for Q in forms:
        mark(Q,n0,n1,flags)
    sf = bytearray(b'\1')*L
    for q in primerange(3,isqrt(10*n1+1)+1):
        if q==5:
            continue
        qq = q*q
        i = (-pow(10,-1,qq)-n0)%qq
        if i<L:
            sf[i::qq] = bytes(1+(L-1-i)//qq)
    eligible = [n for n in range(n0,n1+1) if sf[n-n0] and n%3 in branches
                and n%7 in (0,1,2,5)]
    off = [n for n in eligible if not flags[n-n0]]
    assert len(off)==expected
    cert = [(n,explicit(n)) for n in off]
    misses = [n for n,w in cert if w is None]
    pos = [(w,n,U,X) for n,z in cert if z is not None for w,U,X in [z]]
    print("window,eligible,on-plane,off-plane,certified off-plane,misses:",
          (n0,n1),len(eligible),len(eligible)-len(off),len(off),len(pos),misses)
    if pos:
        print("off-plane record (least w,n,(u,v,w),(X,Y,Z)):",max(pos))
```
