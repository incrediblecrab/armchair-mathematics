```python
from math import gcd, isqrt, prod
from fractions import Fraction
from collections import defaultdict, Counter
from functools import lru_cache
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which
from sympy import factorint, integer_nthroot

print("Integral-point/Thue backends:",
      {x: bool(find_spec(x)) for x in ("sage", "cypari2", "cypari", "flint")},
      {x: which(x) for x in ("sage", "gp", "mwrank", "Magma")},
      "libpari:", find_library("pari"), flush=True)

Hs = [h for h in range(2, 101) if all(e == 1 for e in factorint(h).values())]
D3 = {h: min(1000, 10**7 // h**3) for h in Hs}
D4 = {h: {d for d in range(-31, 32) if d and gcd(h, d) == 1}
      for h in (2, 3, 5, 7, 10, 13, 17, 29)}
D4[29].add(52)
print("Signed (H,d) counts:", 2*sum(D3.values()), sum(map(len, D4.values())))

# A missing residue proves the entire Mordell curve has no integral points.
mods = (64, 81, 49, 13, 19, 31)
possible = {m: {(x**3-y*y) % m for x in range(m) for y in range(m)} for m in mods}
obstructions = Counter()
for h, D in D3.items():
    for d in range(-D, D+1):
        if d:
            for m in mods:
                if h**3*d % m not in possible[m]:
                    obstructions[m] += 1
                    break
print("Certified empty full integral-point lists, by first obstruction:",
      dict(obstructions), "total", sum(obstructions.values()), flush=True)

@lru_cache(None)
def fac(n):
    return {int(l): int(e) for l, e in factorint(n).items()}

def convergent(p, q, k, s):
    if q == 1:
        return (2*p-1)**s < k*2**s and k < (p+1)**s
    b = pow(p, -1, q)
    a = (p*b-1)//q
    return ((p+a)**s < k*(q+b)**s and
            k*(2*q-b)**s < (2*p-a)**s)

counts = defaultdict(Counter)
maxima = defaultdict(dict)
examples = {}
def test(family, h, d, y, p, s):
    A, T = p**s, h*y*y
    assert A-T == d
    counts[family]["point/degree incidences"] += 1
    if gcd(p,T) != 1:
        return
    F = {l: 2*e for l,e in fac(y).items()}
    for l in fac(h):
        F[l] = F.get(l,0)+1
    q = prod(l**(e//s) for l,e in F.items())
    k = T//q**s
    # Maximal extraction gives s-power-free k; squarefree H>1 gives T nonsquare.
    assert T == k*q**s and all(e % s == 0 for e in F.values()) == (k == 1)
    if k < 2:
        return
    P, M = abs(d)*p*k*q, min(A,T)
    R = Fraction(M*M, P**3)
    big = Fraction(max(A,T)**2, P**3)
    cv = convergent(p,q,k,s)
    cert = (h,d,y,p,s,q,k,M,P)
    counts[family]["eligible before CF"] += 1
    counts[family]["q>=2"] += q >= 2
    counts[family]["convergents"] += cv
    counts[family]["convergents with q>=2"] += cv and q >= 2
    for label, score, keep in (("all/min",R,True), ("CF/min",R,cv),
                               ("CF/max",big,cv), ("CF q>=2/min",R,cv and q>=2)):
        if keep and (label not in maxima[family] or score > maxima[family][label][0]):
            maxima[family][label] = (score,cert)
    if (family,h,d,p,s) in (("quartic",5,1,3,4),("quartic",29,52,7,4)):
        examples[h,d] = (cert,R,big,cv)
    if R >= 1:
        print("THRESHOLD", family, cert, R, cv, flush=True)

def powers(limit, lo):
    out = defaultdict(list)
    for r in range(lo, limit.bit_length()):
        pmax = int(integer_nthroot(limit,r)[0])
        for p in range(2,pmax+1):
            out[p**r].append((p,r))
    return out

# Exhaust the POINT FILTER in two explicit boxes, not the underlying curves.
U = 10**10
us = powers(U, 2)
for u, reps in us.items():
    A = u**3
    for h,D in D3.items():
        yl = isqrt(max(0,(A-D-1)//h))+1
        yr = isqrt((A+D)//h)
        for y in range(yl,yr+1):
            d = A-h*y*y
            if not d:
                continue
            X,Y = h*u,h*h*y
            assert Y*Y == X**3-h**3*d
            for p,r in reps:
                test("Mordell",h,d,y,p,3*r)
print("Mordell box p^r <=", U, "distinct tested powers", len(us), flush=True)

Z = 250000
extra = powers(Z,2)
for z in range(2,Z+1):
    A = z**4
    for h,ds in D4.items():
        D = 52 if h == 29 else 31
        yl = isqrt(max(0,(A-D-1)//h))+1
        yr = isqrt((A+D)//h)
        for y in range(yl,yr+1):
            d = A-h*y*y
            if d not in ds:
                continue
            X,Y = h*z*z,h*h*z*y
            assert Y*Y == X**3-h*h*d*X
            for p,m in [(z,1),*extra.get(z,())]:
                test("quartic",h,d,y,p,4*m)

print("Quartic box z=p^m <=",Z)
print("Certificate tuple: (H,d,y,p,s,q,k,M,P)")
for f in counts:
    print(f,dict(counts[f]))
    for label,(score,cert) in maxima[f].items():
        print(f,label,str(score),cert)
print("Controls", examples)
assert examples[5,1][1] == Fraction(32,135) and examples[5,1][3]
```

