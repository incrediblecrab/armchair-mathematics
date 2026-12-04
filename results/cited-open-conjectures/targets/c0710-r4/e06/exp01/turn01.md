```python
from pathlib import Path
from itertools import product
from math import gcd, isqrt

# Look for the cited classification or its data in the supplied workspace only.
keys = ("1301.5122", "s1461157013000259", "xarles", "rudin")
print("Local source candidates:", sorted(
    str(p) for p in Path(".").rglob("*")
    if any(k in p.name.lower() for k in keys) and p.is_file()
))

def hits(a, q, n):
    return [i for i in range(n) if a+i*q >= 0 and isqrt(a+i*q)**2 == a+i*q]

# Embed the benchmark 52-window at each of its three possible offsets.
# Reversing the entire 54-window reflects the reported indices.
for offset in range(3):
    print("benchmark extension", offset, hits(1-24*offset, 24, 54))

# Test the proposed four anchors separately, without assuming they are forced.
# For a != 0, t=q/a, u=52+2756*t gives E: y^2=u(u+1)(u+2704).
# The three factors are 52(1+53t), 53(1+52t), 2756(1+t).
roots = (0, -1, -2704)
bad = (2, 3, 13, 17, 53)

def sc(z, p):
    assert z
    v = 0
    while z % p == 0:
        v ^= 1
        z //= p
    if p == 2:
        return v | ({1:0, 3:3, 5:2, 7:1}[z % 8] << 1)
    return v | (2 * (pow(z % p, (p-1)//2, p) != 1))

def paircode(a, b, p):
    return sc(a, p) | (sc(b, p) << (3 if p == 2 else 2))

def kummer_at_root(r):
    return tuple(
        r-e if r != e else (r-roots[(i+1)%3])*(r-roots[(i+2)%3])
        for i,e in enumerate(roots)
    )

local = {}
for p in bad:
    span = {0}
    witnesses = []
    def add(a, b, tag):
        c = paircode(a, b, p)
        if c not in span:
            span.update([c ^ h for h in span])
            witnesses.append((tag, c))

    for r in roots:
        a,b,_ = kummer_at_root(r)
        add(a,b,("torsion",r))

    # Odd p: #E(Q_p)/2 = 4; p=2: it is 8 (all 2-torsion is rational).
    target = 8 if p == 2 else 4
    for h,d,e,j in product(range(7), (1,4,16), roots, range(-2*p,2*p+1)):
        if len(span) == target:
            break
        n = d*e + j*p**h
        vals = [(n-d*r)*d for r in roots]  # squareclasses at u=n/d
        if all(vals) and sc(vals[0]*vals[1]*vals[2],p) == 0:
            add(*vals[:2],("u",n,d))
    assert len(span) == target, (p, witnesses)
    local[p] = span
    print("local Kummer basis (x witness, bit code)", p, witnesses)

def signed_products(ps):
    out = [1,-1]
    for p in ps:
        out += [p*x for x in out]
    return out

# Odd valuations of u-e_i can occur only at primes dividing a root
# difference involving e_i: negative valuations of u are always even.
# At infinity u and u+1 must have the same sign.
sel = [(a,b) for a,b in product(signed_products((2,13)),signed_products((3,17,53)))
       if a*b > 0 and all(paircode(a,b,p) in local[p] for p in bad)]
print("Selmer squareclass pairs (u,u+1):", sorted(sel))
print("rank upper bound:", (len(sel).bit_length()-1)-2)

g = 0
for p in (5,7,11,19,23,29,31):
    order = 1
    for u in range(p):
        z = u*(u+1)*(u+2704) % p
        order += 1 if not z else (2 if pow(z,(p-1)//2,p) == 1 else 0)
    g = gcd(g,order)
    print("good reduction", p, order)
print("torsion order divides", g)
if len(sel) > 4:
    found = []
    for d in range(1,41):
        d2 = d*d
        for n in range(-4000,8001):
            if gcd(n,d) != 1:
                continue
            z = n*(n+d2)*(n+2704*d2)
            if z > 0 and isqrt(z)**2 == z:
                if n not in (52*d2,-52*d2):
                    found.append((n,d2,isqrt(z),d**3))
                    if len(found) == 6:
                        break
        if len(found) == 6:
            break
    print("non-obvious rational points (u num,den,y num,den):", found)
```
