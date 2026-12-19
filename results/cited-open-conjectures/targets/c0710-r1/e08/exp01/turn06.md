```python
from functools import lru_cache
from itertools import combinations
from math import gcd
import numpy as np

# Independent certificate attempt: start with ALL raw joins. Use only symmetric
# quartets {0,u,v,u+v}; do not import a previous sieve, file or rank table.
@lru_cache(None)
def primes(n):
    n = abs(n)
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p+2
    return tuple(out + ([n] if n > 1 else []))

@lru_cache(None)
def qr(m):
    return frozenset(i*i % m for i in range(m))

@lru_cache(None)
def classes(B):
    ds = [1]
    for p in primes(B):
        ds += [p*d for d in ds]
    return tuple(ds + [-d for d in ds])

@lru_cache(None)
def local(d,A,b,p):
    # Both primitive projective charts of n^2=d*u^4+A*u^2*v^2+b*v^4.
    m = {2:512,3:81,5:125,7:49}.get(p,p*p)
    squares = qr(m)
    return (any(((d*z+A)*z+b) % m in squares for z in squares)
            or any(((b*z+A)*z+d) % m in squares
                   for z in {i*i % m for i in range(0,m,p)}))

def image_bound(A,B,ps,limit):
    n = 0
    for d in classes(B):
        b = B//d
        if d < 0 and b < 0 and (A <= 0 or A*A < 4*B):
            continue
        if all(local(d,A,b,p) for p in ps):
            n += 1
            if n > limit:
                break
    return n

good_primes = [p for p in range(3,252,2) if primes(p)==(p,)]

def certificate(u,v):
    D,E = v*v-u*u,v*v
    # E(Q) already has eight points: full 2-torsion and a half of (E,0)
    # with x=v(v+u). Two good odd reductions bounding torsion by 8 suffice.
    g = 0
    reductions = []
    for p in good_primes:
        if D*E*(D-E) % p == 0:
            continue
        squares = qr(p)
        n = 1
        for x in range(p):
            k = x*(x-D)*(x-E) % p
            n += 1 if k==0 else 2 if k in squares else 0
        assert n % 8 == 0
        if gcd(g,n) != g:
            reductions.append((p,n))
            g = gcd(g,n)
        if g == 8:
            break
    if g != 8:
        return None
    ps = sorted({2,*primes(D),*primes(E),*primes(E-D)})
    for e,f,h in ((0,D,E),(E,0,D),(D,0,E)):
        A,B = 2*e-f-h,(e-f)*(e-h)
        s = image_bound(A,B,ps,4)
        assert s
        if s > 4:
            continue
        t = image_bound(-2*A,A*A-4*B,ps,4//s)
        assert s*t >= 4
        if s*t == 4:
            return (e,s,t,tuple(reductions))
    return None

certs = {}
for span in range(3,57):
    for u in range(1,(span+1)//2):
        v = span-u
        if gcd(u,v)==1:
            cert = certificate(u,v)
            if cert is not None:
                certs[u,v] = cert
print("certified symmetric primitive quartet shapes:",len(certs),flush=True)

# For any positive slope R, x=v(u+v)+uv(u+v)R would be a rational
# abscissa on y^2=x(x-D)(x-E), strictly larger than v(v+u).
# With rank zero and torsion order eight, all finite abscissae are
# 0,D,E,v(v+u),v(v-u). Thus EACH certified shape is impossible.
def mask(I):
    return sum(1 << i for i in I)
parts = []
for t in range(7):
    forced = mask((t,t+25,t+50))
    u,v = (tuple(range((t+k)%5,57,5)) for k in (-1,1))
    A,B = ([mask(s) for s in combinations(w,5)] for w in (u,v))
    parts.append((np.array(A,dtype=np.uint64)[:,None] |
                  np.array(B,dtype=np.uint64)[None,:] | np.uint64(forced)).ravel())
ms = np.concatenate(parts)
ix = [int.from_bytes(np.packbits((ms & np.uint64(1<<j))!=0,bitorder="little").tobytes(),
                     "little") for j in range(57)]
full = (1<<len(ms))-1
def counts(m):
    out = []
    for p in parts:
        out.append((m&((1<<len(p))-1)).bit_count())
        m >>= len(p)
    return out

covers = {}
block_cuts = 0
for u,v in certs:
    killed = 0
    for h in range(1,56//(u+v)+1):
        placed = 0
        for j in range(57-h*(u+v)):
            placed |= ix[j]&ix[j+h*u]&ix[j+h*v]&ix[j+h*(u+v)]
        if h % 5 == 0:
            block_cuts |= placed
        killed |= placed
    if killed:
        covers[u,v] = killed
total_cut = 0
for m in covers.values():
    total_cut |= m
print("raw by t:",counts(full),"total",len(ms))
print("after certified stride-5 symmetric quartets:",counts(full & ~block_cuts))
print("after all certified symmetric quartets:",counts(full & ~total_cut),
      "total",(full & ~total_cut).bit_count(),flush=True)

# A small independently reproducible list, not claimed minimum.
todo = total_cut
greedy = []
while todo:
    s = min(covers,key=lambda k:(-(todo&covers[k]).bit_count(),k))
    greedy.append(s)
    todo &= ~covers[s]
for s in reversed(greedy.copy()):
    union = 0
    for k in greedy:
        if k != s:
            union |= covers[k]
    if union == total_cut:
        greedy.remove(s)
print("irredundant cover size:",len(greedy))
print("cover as pairs (u,v) for {0,u,v,u+v}:",sorted(greedy))
print("certificates (u,v): (translated root, image bounds, (good prime, point count)s):")
for s in sorted(greedy):
    print(s,certs[s])
```
