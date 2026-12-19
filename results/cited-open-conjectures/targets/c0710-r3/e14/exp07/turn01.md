```python
from math import gcd, isqrt, prod
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import divisors
from sympy.ntheory.factor_ import perfect_power
from sympy.ntheory.primetest import mr

@lru_cache(None)
def divs(n):
    return tuple(map(int, divisors(n)))

bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

def prime(p):
    if p <= 37:
        return p in bases
    assert p < 318665857834031151167461
    return bool(mr(p, bases))

@lru_cache(None)
def pp(P):
    if prime(P):
        return (P, 1)
    t = perfect_power(P)
    if t and prime(int(t[0])):
        return tuple(map(int, t))
    return None

def search(big, shapes):
    D = 280 * prod(big)
    parts = [(1, 1, 1)]
    for p in big:
        parts = [v for A,B,H in parts for v in
                 ((A*p,B,H), (A,B*p,H), (A,B,H*p))]
    av,bv,hv = np.array(parts, dtype=np.int64).T
    masks = []
    def bits(v):
        return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")
    for p in big:
        inv = [0] + [pow(i, -1, p) for i in range(1,p)]
        ratio = (av % p) * np.array(inv)[bv % p] % p
        assigned = hv % p != 0
        masks.append((p, inv, bits(assigned),
                      [bits((~assigned) & (ratio == r)) for r in range(p)]))
    size = len(parts)
    allbits = (1 << size) - 1
    nbytes = (size+7)//8
    stats = Counter()
    triples = set()
    for d,n in shapes:
        for cs in divs(70*d):
            fs = 70*d//cs
            if gcd(gcd(cs,fs), 70) != 1:
                continue
            g = gcd(d,cs)
            j,C0 = d//g, cs//g
            # c=2C, E=2F, C=cs*A*B, F=fs*H. Choose signed z.
            # k,l = j*F*P+(2n-d)*C/g -/+ j*z. They are positive.
            # At each big prime in C, k+l is a unit: put its entire square
            # in k or in l. Thus k=k0*A^2, l=l0*B^2.
            M = 4*C0*C0*n*(n-d)
            for k0 in divs(M):
                l0 = M//k0
                if gcd(gcd(k0,l0), gcd(C0,35)) > 1:
                    continue
                stats["oriented_factor_pairs"] += size
                # X*Y=T*P with X=k0*A-2n*C0*B,
                # Y=k0*A-2(n-d)*C0*B, T=2*k0*j*fs*H.
                # First impose H | X*Y using exact residue-class bitsets.
                mask = allbits
                for p,inv,free,rs in masks:
                    r = 2*C0*inv[k0%p] % p
                    mask &= free | rs[n*r%p] | rs[(n-d)*r%p]
                ids = np.flatnonzero(np.unpackbits(
                    np.frombuffer(mask.to_bytes(nbytes, "little"), dtype=np.uint8),
                    bitorder="little")).tolist()
                stats["after_H"] += len(ids)
                t0 = 2*k0*j*fs
                xn, yn = 2*n*C0, 2*(n-d)*C0
                for idx in ids:
                    A,B,H = parts[idx]
                    Y = k0*A-yn*B
                    T = t0*H
                    # Choose z congruent to F*P-C modulo P (possible for
                    # primitive roots at an odd prime power). Then P | X
                    # because A*X=j*(F*P-C-z) and gcd(A,P)=1. Hence Y | T.
                    if not Y or T % Y:
                        continue
                    X = k0*A-xn*B
                    P,rem = divmod(X, T//Y)
                    if rem or P <= 1 or gcd(P,D) != 1:
                        continue
                    stats["integral_coprime_P"] += 1
                    if not pp(P):
                        continue
                    C,F = cs*A*B, fs*H
                    x,y = abs(F*P-C), F*P+C
                    q = D*P
                    if gcd(x,q) != 1:
                        continue
                    zz = x*x+n*q
                    z = isqrt(zz)
                    if z*z != zz:
                        continue
                    assert y*y == x*x+d*q
                    c,E = 2*C,2*F
                    W = d*E*P+c*(2*n-d)
                    U,V = 2*d*z-W, 2*d*z+W
                    assert U*V == 4*c*c*n*(d-n)
                    assert (V-U)//2-c*(2*n-d) == d*E*P
                    triples.add((P,d,n,x))
    return D,stats,triples

start = monotonic()
_,_,control = search((), [(1,2)])
assert (3,1,2,1) in control  # 1, 29^2, 41^2 at difference 840
big = (11,13,17,19,23,29,31,37,41,43,47)
D,stats,triples = search(big, [(d,n) for n in range(2,11) for d in range(1,n)])
print("D",D,"counts",dict(stats),"primitive_triples",len(triples),flush=True)
print("distinct P",len({P for P,d,n,x in triples}),
      "triple counts by exponent",dict(Counter(pp(P)[1] for P,d,n,x in triples)),
      "example triples (P,d,n,x)",sorted(triples)[:8],flush=True)

seeds = {}
for P,d,n,x in triples:
    seeds[P,x] = min(seeds.get((P,x),n),n)
hist = Counter()
best = None
def square(t):
    return t >= 0 and isqrt(t)**2 == t
for (P,x),n in sorted(seeds.items()):
    q = D*P
    bmax = 76-n
    mask = sum(1 << (i+bmax) for i in range(-bmax,77) if square(x*x+i*q))
    for b in range(bmax+1):
        m = ((mask >> (bmax-b)) & ((1<<77)-1)).bit_count()
        hist[m] += 1
        if best is None or m > best[0]:
            a = x*x-b*q
            hits = [(i,isqrt(a+i*q)) for i in range(77) if square(a+i*q)]
            assert len(hits) == m
            best = (m,P,q,a,hits)
bench = [(i,isqrt(1+24*i)) for i in range(77) if square(1+24*i)]
print("distinct seeds",len(seeds),"seed-placement histogram",dict(sorted(hist.items())))
print("best (count,P,q,a,index/root pairs)",best)
print("benchmark",bench,"seconds",round(monotonic()-start,2))
```
