```python
from math import prod
from fractions import Fraction
from collections import Counter
import numpy as np
from sympy import nextprime

R, H = 1200, 4097
u = [r*(r+1) for r in range(R+1)]
U = np.array(u, dtype=np.int64)
bb, aa = np.tril_indices(R+1, -1)
odd = ((aa ^ bb) & 1) != 0
aa, bb = aa[odd], bb[odd]
p1 = int(nextprime(2*R+2))
p2 = int(nextprime(p1+30))

# With p > 2R+1, all radius differences u_y-u_x and all 2r+1
# are units. At most one edge has a zero numerator or denominator.
# Crossing it cannot satisfy its ratio equation, even after clearing
# denominators. On either regular segment W is proportional to D.
def rows(p):
    inv = [0] + [pow(i, -1, p) for i in range(1,p)]
    oddpart = [((2*r+3)*inv[2*r+1]) % p for r in range(R)]
    for h in range(p):
        cut = h if h < R else p-h-2
        if not 0 <= cut < R:
            cut = -1
        w = [1]*(R+1)
        for r in range(R):
            if r != cut:
                w[r+1] = w[r]*oddpart[r]*(h-r)*inv[(h+r+2)%p] % p
        w = np.array(w, dtype=np.int32)
        v = (w*U % p).astype(np.int32)
        yield cut,w,v

# The simultaneous ratio test is exactly (W_b,V_b)=(W_a,V_a)+(W_c,V_c),
# where V_r=u_r W_r. A nonzero pair uniquely identifies its radius mod p.
def first_sieve(p):
    lookup = np.full(p*p, -1, dtype=np.int16)
    rs = np.arange(R+1, dtype=np.int16)
    survivors = set()
    for cut,w,v in rows(p):
        keys = w+p*v
        lookup[keys] = rs
        dc = (w[bb]-w[aa]) % p
        vc = (v[bb]-v[aa]) % p
        cc = lookup[dc+p*vc]
        ix = np.flatnonzero(cc > bb)
        a,b,c = aa[ix],bb[ix],cc[ix]
        ok = (((b^c)&1) != 0) & ((a > cut) | (c <= cut))
        survivors.update(zip(a[ok].tolist(),b[ok].tolist(),c[ok].tolist()))
        lookup[keys] = -1
    return survivors

def next_sieve(p, triples):
    if not triples:
        return set()
    a,b,c = np.array(sorted(triples),dtype=np.int32).T
    keep = np.zeros(len(a), dtype=bool)
    for cut,w,v in rows(p):
        keep |= (((w[a]+w[c]-w[b]) % p == 0) &
                 ((v[a]+v[c]-v[b]) % p == 0) &
                 ((a > cut) | (c <= cut)))
    return set(zip(a[keep].tolist(),b[keep].tolist(),c[keep].tolist()))

def summary(s):
    return len(s),sum(a >= 1 and min(b-a,c-b) >= 3 for a,b,c in s)

def products(h,x,y):
    return ((2*y+1)*prod(range(h-y+1,h-x+1)),
            (2*x+1)*prod(range(h+x+2,h+y+2)))

def certify(h,a,b,c):
    w = {a:Fraction(1)}
    for r in range(a,c+1):
        w[r+1] = w[r]*Fraction(h-r,h+r+1)
    ext = {z for r in (a,b,c) for z in (-1-r,r)}
    profiles = {"extension":ext}
    if a >= 1 and min(b-a,c-b) >= 3:
        profiles["adjacent"] = ext | {-z for z in ext}
    for name,offsets in profiles.items():
        moments = [sum((-1 if (h+z)&1 else 1)*w[abs(z)]*(h+z)**j
                       for z in offsets) for j in range(5)]
        print("HIT",name,(h,a,b,c),"offsets",sorted(offsets),
              "m0..4/C(2h,h+a)",list(map(str,moments)),flush=True)
        assert not any(moments[:4])

print("all h >= 4097; c <=",R,"counts (all odd gaps, adjacent eligible)",
      (sum((R-int(b)+1)//2 for b in bb),
       sum((R-int(b)-1)//2 for a,b in zip(aa,bb)
           if a >= 1 and b-a >= 3 and b+3 <= R)),flush=True)
s = first_sieve(p1)
print("after modulus",p1,summary(s),flush=True)
s = next_sieve(p2,s)
print("after modulus",p2,summary(s),flush=True)
outcomes = Counter()
for a,b,c in sorted(s):
    A,B,C = u[a],u[b],u[c]
    P,Q = C-A,C-B
    margin = (2*b+1)*Q-(2*a+1)*P
    if margin <= 0:
        outcomes["above_or_at_limit"] += 1
        continue
    def sign(h):
        x,y = products(h,a,b)
        return x*Q-y*P
    if sign(H) > 0:
        outcomes["below_minimum"] += 1
        continue
    lo,hi = H-1,(2*b+1)*Q*(B-A)//margin+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if sign(mid) >= 0:
            hi = mid
        else:
            lo = mid
    if sign(hi) != 0:
        outcomes["noninteger_first_crossing"] += 1
        continue
    x,y = products(hi,b,c)
    if x*(C-A) != y*(B-A):
        outcomes["only_first"] += 1
        continue
    outcomes["both"] += 1
    certify(hi,a,b,c)
print("exact monotone search on modular survivors:",dict(outcomes))
```
