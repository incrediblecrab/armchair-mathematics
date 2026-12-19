```python
from functools import lru_cache
from math import gcd, isqrt, prod
from sympy import factorint, isprime, primerange

# Exhaust the B=67 progression over the full deterministic 64-bit primality range.
qs = [int(q) for q in primerange(3, 68) if q % 4 == 3]
a, d = 431, 840
for q in qs[2:]:
    a += d * (((pow(2, -1, q) - a) * pow(d, -1, q)) % q)
    d *= q
assert gcd(a, d) == 1 and all(2*a % q == 1 for q in qs)
p0 = 10_000_002 + (a - 10_000_002) % d
ps = [p for p in range(p0, 2**64, d) if isprime(p)]
print("B=67 CRT:", (a,d), "all primes:", len(ps),
      "first and last:", (ps[0],ps[-1]), flush=True)

@lru_cache(maxsize=4096)
def split(q):
    if q == 2:
        return 1, 1
    assert q % 4 == 1
    z = 2
    while pow(z, (q-1)//2, q) == 1:
        z += 1
    r = pow(z, (q-1)//4, q)
    assert (r*r+1) % q == 0
    u, v = q, min(r, q-r)
    while v*v > q:
        u, v = v, u % v
    b = isqrt(q-v*v)
    assert v*v+b*b == q
    return v, b

def squares(m):
    # Return either an exact pair or a certified odd-valuation prime.
    for q in small:
        if m % q == 0:
            s = m//q
            odd = True
            while s % q == 0:
                s //= q
                odd = not odd
            if odd:
                return q
    fs = {int(q):int(e) for q,e in factorint(m).items()}
    assert prod(q**e for q,e in fs.items()) == m
    bad = [q for q,e in fs.items() if q % 4 == 3 and e % 2]
    if bad:
        q = min(bad)
        assert q < 2**64 and isprime(q) and m//(q**fs[q]) % q != 0
        return q
    u, v = 1, 0
    scale = prod(q**(e//2) for q,e in fs.items())
    for q,e in fs.items():
        if e % 2:
            x,y = split(q)
            u,v = u*x-v*y, u*y+v*x
    u,v = scale*u,scale*v
    assert u*u+v*v == m
    return u,v

small = [int(q) for q in primerange(3,1000) if q % 4 == 3]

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
    assert 0 not in (u,v,w) and len({abs(u),abs(v),5*w}) == 3
    return (n,(u,v,w),(x,y,z))

assert factorint(25*21**2-1) == {2:4,13:1,53:1}
rows = []
for p in ps:
    t = 2*p
    W = isqrt(t)//5
    assert t % 16 == 14 and W >= 21
    for w in range(1,W+1):
        if w % 4 == 0:  # odd part of m_w is 3 mod 4, including at w=0
            continue
        dec = squares(t-25*w*w)
        if isinstance(dec, tuple):
            cert = witness(p,w,dec)
            break
    else:
        print("MISS",p,(p-1)//10,"(w, blocking prime, exact odd exponent):",flush=True)
        for j in range(W+1):
            q,e = min((int(q),int(e)) for q,e in factorint(t-25*j*j).items()
                      if q % 4 == 3 and e % 2)
            assert q < 2**64 and isprime(q)
            print(j,q,e)
        raise SystemExit
    hit21 = w == 21
    if w < 21:
        other = squares(t-25*21**2)
        hit21 = isinstance(other,tuple)
        if hit21:
            witness(p,21,other)
    rows.append((p,w,hit21,cert))

for B in (67,71,79,83,103):
    extra = [int(q) for q in primerange(68,B+1) if q % 4 == 3]
    sub = [r for r in rows if all((2*r[0]-1) % q == 0 for q in extra)]
    if not sub:
        print("B",B,"empty")
        continue
    rec = max(sub, key=lambda r:(r[1],-r[0]))
    print("B",B,"primes",len(sub),"misses 0","w=21 works",sum(r[2] for r in sub),
          "max least w",rec[1],"ties",sum(r[1]==rec[1] for r in sub),
          "first attaining p",rec[0],"certificate (n,(u,v,w),(x,y,z))",rec[3],
          flush=True)
print("Largest prime certificate:", rows[-1][0], rows[-1][3])
```
