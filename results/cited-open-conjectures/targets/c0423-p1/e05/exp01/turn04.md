```python
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod
from sympy import factorint, isprime, primerange

# Extend w=21 to a quadratic family immune to every selected prime,
# even if B grows with p. Put b=5k+2 and exclude 3|b.
# 5w-1 = (3b+4)^2 + b^2; 5w+1 = (3b+3)^2 + (b+3)^2.
# The coordinate gcds divide 4 and 6, respectively, and neither has
# a factor 3. Thus no prime 3 mod 4 divides either norm.
def immune_slices(W):
    R = isqrt(50*W-26)
    rows = []
    for k in range(-((R+32)//50), (R-32)//50+1):
        if k % 3 == 2:
            continue
        b = 5*k+2
        w = 50*k*k+64*k+21
        assert 50*w == (50*k+32)**2+26 and 1 <= w <= W and w % 2
        assert (3*b+4)**2+b*b == 5*w-1
        assert (3*b+3)**2+(b+3)**2 == 5*w+1
        assert 4 % gcd(3*b+4,b) == 0 and gcd(3*b+3,b+3) in (1,2)
        rows.append((w,k))
    rows.sort()
    assert len({w for w,k in rows}) == len(rows)
    return rows

a,d = 431,840
for q in primerange(11,68):
    if q % 4 == 3:
        a += d*(((pow(2,-1,q)-a)*pow(d,-1,q)) % q)
        d *= q
p0 = 10_000_002 + (a-10_000_002) % d
ps = [p for p in range(p0,2**64,d) if isprime(p)]
assert len(ps) == 2497
rows = immune_slices(isqrt(2*ps[-1])//5)
ws = [w for w,k in rows]

@lru_cache(maxsize=4096)
def split(q):
    assert q % 4 == 1
    z = 2
    while pow(z,(q-1)//2,q) == 1:
        z += 1
    r = pow(z,(q-1)//4,q)
    assert (r*r+1) % q == 0
    x,y = q,min(r,q-r)
    while y*y > q:
        x,y = y,x%y
    v = isqrt(q-y*y)
    assert y*y+v*v == q
    return y,v

small = [int(q) for q in primerange(71,1000) if q % 4 == 3]

def decide(m):
    assert m > 0 and m % 8 == 5
    for q in small:
        if m % q == 0:
            s,e = m,0
            while s % q == 0:
                s //= q
                e += 1
            if e % 2:
                return None,(q,e)
    fs = {int(q):int(e) for q,e in factorint(m).items()}
    assert prod(q**e for q,e in fs.items()) == m
    bad = sorted(q for q,e in fs.items() if q % 4 == 3 and e % 2)
    if bad:
        q = bad[0]
        e = fs[q]
        assert q < 2**64 and isprime(q) and m//q**e % q
        return None,(q,e)
    u,v = 1,0
    scale = prod(q**(e//2) for q,e in fs.items())
    for q,e in fs.items():
        if e % 2:
            x,y = split(q)
            u,v = u*x-v*y,u*y+v*x
    u,v = scale*u,scale*v
    assert u*u+v*v == m
    return (u,v),None

def witness(p,w,pair):
    u,v = pair
    if u % 2 == 0:
        u,v = v,u
    if u % 5 != 1:
        u = -u
    if v % 5 != 1:
        v = -v
    x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
    n = (p-1)//10
    assert (10*x+1,5*(y+z)+1,y-z) == (u,v,w)
    assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == n
    return n,(u,v,w),(x,y,z)

print("Quadratic-family immune w through 894:", immune_slices(894))
print("B=67 primes:", len(ps), "immune-slice counts at endpoints:",
      [bisect_right(ws,isqrt(2*p)//5) for p in (ps[0],ps[-1])], flush=True)

ranks = Counter()
hardest = None
no_hit = []
for p in ps:
    W = isqrt(2*p)//5
    blockers = []
    for i,(w,k) in enumerate(rows,1):
        if w > W:
            break
        pair,block = decide(2*p-25*w*w)
        if pair is not None:
            cert = witness(p,w,pair)
            ranks[i] += 1
            if hardest is None or i > hardest[0]:
                hardest = (i,p,w,k,cert,blockers)
            break
        q,e = block
        assert q > 67 and (2*p-25*w*w) % q**(e+1) != 0
        blockers.append((w,q,e))
    if len(blockers) == bisect_right(ws,W):
        no_hit.append(p)

print("No witness within quadratic subfamily (not global misses):",no_hit)
print("First represented immune slice, rank -> prime count:",sorted(ranks.items()))
print("Largest rank, first p attaining it, w, k, (n,f witness,P witness),"
      " earlier (immune w,blocking prime,odd exponent):",hardest,flush=True)

# For the prime that required w=105 without restriction, count *all*
# representations obtainable as slices of this immune quadratic family.
p = 1542791735635773431
W = isqrt(2*p)//5
num = good = 0
first = None
for w,k in rows[:bisect_right(ws,W)]:
    num += 1
    pair,block = decide(2*p-25*w*w)
    if pair is not None:
        good += 1
        if first is None:
            first = (k,w,witness(p,w,pair))
print("Unrestricted least-w record p:",p,"W:",W,"immune slices:",num,
      "actually represented immune slices:",good,"first (k,w,certificate):",first)
```
