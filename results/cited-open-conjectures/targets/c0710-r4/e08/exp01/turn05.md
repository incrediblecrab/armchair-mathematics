```python
from math import gcd, isqrt
from fractions import Fraction as F
from collections import Counter
import numpy as np
from sympy import primerange

# Exhaust boxes in the independent directions from turn 4. A fifth hit
# must survive at the SAME index at every good prime. This tests enormous
# coefficients without first constructing the corresponding rational point.
FULL = (1 << 55) - 1
PRIMES = list(map(int, primerange(59, 420)))

def add(P, Q, A, B, p=None):
    if P is None: return Q
    if Q is None: return P
    x,y = P
    z,w = Q
    if p is None:
        if x == z and y == -w: return None
    elif x == z and (y+w) % p == 0:
        return None
    num,den = (3*x*x+2*(B-A)*x-A*B, 2*y) if x == z else (w-y,z-x)
    m = num/den if p is None else num*pow(den,-1,p) % p
    h = m*m-(B-A)-x-z
    k = m*(x-h)-y
    return (h,k) if p is None else (h%p,k%p)

def multiples(P,A,B,p):
    out = [None]
    while True:
        Q = add(out[-1],P,A,B,p)
        if Q is None: return out
        out.append(Q)
        assert len(out) <= p+1+isqrt(4*p)

def mul(n,P,A,B):
    if n < 0: return mul(-n,(P[0],-P[1]),A,B)
    Q = None
    while n:
        if n & 1: Q = add(Q,P,A,B)
        n //= 2
        if n: P = add(P,P,A,B)
    return Q

def table(A,B,d,e,T,basis,p):
    c = 54*d
    assert (2*A*B*(A+B)*e*c) % p
    def reduce(P):
        if P is None: return None
        return tuple(v.numerator*pow(v.denominator,-1,p)%p for v in P)
    base = add((c%p,c*e%p),reduce(T),A,B,p)
    dirs = []
    for R in basis:
        R = reduce(R)
        dirs.append(multiples(add(R,R,A,B,p),A,B,p))
    if len(dirs) == 1: dirs.append([None])
    squares = {j*j%p for j in range(p)}
    inv = pow(e*c,-1,p)
    anchors = sum(1<<i for i in [0,d,e,54])
    def mask(x):
        s = (x-c)*inv%p
        return sum(1<<i for i in range(55) if (1+i*s)%p in squares)
    masks = [mask(x) for x in range(p)]
    out = np.empty((len(dirs[0]),len(dirs[1])),dtype=np.uint64)
    for i,R in enumerate(dirs[0]):
        Q = add(base,R,A,B,p)
        for j,S in enumerate(dirs[1]):
            V = add(Q,S,A,B,p)
            # At infinity leave every index possible: never reject on a pole.
            z = FULL if V is None else masks[V[0]]
            assert z & anchors == anchors
            out[i,j] = z ^ anchors
    return out

R1 = [(F(69277,1156),F(125082945,39304))]
R2 = [(F(-16),F(888)),(F(-51),F(2703))]
for A,B,d,e,T,basis,L in [
    (1,2808,1,53,None,R1,1<<21),
    (1,2808,1,53,(F(1),F(0)),R1,1<<21),
    (2,2754,1,52,None,R2,4096),
    (2,2754,2,53,None,R2,4096)
]:
    tabs = [table(A,B,d,e,T,basis,p) for p in PRIMES]
    ns = np.arange(-L,L+1) if len(basis)==2 else np.array([0])
    step = max(1,(1<<18)//len(ns))
    remaining = Counter()
    final = []
    distant = Counter()
    for lo in range(-L,L+1,step):
        ms = np.arange(lo,min(lo+step,L+1))
        z = None
        for tab in tabs[:8]:
            v = tab[(ms%tab.shape[0])[:,None],(ns%tab.shape[1])[None,:]]
            if z is None: z = v
            else: z &= v
        i,j = np.nonzero(z)
        z,m,n = z[i,j],ms[i],ns[j]
        remaining[8] += len(z)
        for k,tab in enumerate(tabs[8:],9):
            if not len(z): break
            z &= tab[m%tab.shape[0],n%tab.shape[1]]
            if k%4 == 0 or k==len(tabs):
                use = z!=0
                z,m,n = z[use],m[use],n[use]
                remaining[k] += len(z)
        for i,j,w in zip(m,n,z):
            i,j,w = int(i),int(j),int(w)
            if max(abs(i),abs(j))>40:
                distant[4+w.bit_count()] += 1
            else:
                final.append((i,j,w))
    print("anchors",(d,e),"torsion shift",str(T),"coefficient radius",L,
          "lattice points",(2*L+1)*len(ns),"primes",len(tabs),
          "possible fifth after 8,16,32,all primes",
          [remaining[k] for k in (8,16,32,len(tabs))],
          "distant survivors by rigorous hit upper bound",sorted(distant.items()),
          flush=True)
    hist = Counter()
    for i,j,w in final:
        c = 54*d
        P = add((F(c),F(c*e)),T,A,B)
        for k,R in zip((i,j),basis):
            P = add(P,mul(2*k,R,A,B),A,B)
        if P is None or P[0] <= c:
            hist["pole, zero or negative slope"] += 1
            continue
        s = (P[0]-c)/(e*c)
        h,b = s.numerator,s.denominator
        hits = {}
        for k in range(55):
            t = b*(b+k*h)
            r = isqrt(t)
            if r*r == t: hits[k] = r
        assert {0,d,e,54} <= hits.keys()
        assert all((w>>k)&1 for k in hits if k not in (0,d,e,54))
        hist[str(len(hits))] += 1
        if len(hits)>=5:
            t = F(hits[d]-b,hits[54]-b)
            print("positive fifth:",(i,j),"u/v",str(t),"indices",list(hits))
        if len(hits)>=13:
            print("STRICT WIN: a,q =",b*b,b*h,"index-root pairs",list(hits.items()))
    print("exact rescoring of small-coordinate sieve survivors:",dict(hist),flush=True)
```
