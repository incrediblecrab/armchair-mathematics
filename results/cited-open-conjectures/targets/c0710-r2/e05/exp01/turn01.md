```python
from itertools import combinations
from math import gcd, isqrt, prod
from fractions import Fraction
from shutil import which
from ctypes.util import find_library
from sympy import factorint

D = (121, 625, 1849, 2809)
Bs = [B for n in (3, 4) for B in combinations((0,) + D, n)
      if len(set(B).intersection(D)) >= 3]
print("Backends:", {s: which(s) for s in ("gp", "sage", "Magma", "mwrank")},
      "libpari:", find_library("pari"), flush=True)

def extend(space, z):
    if z in space:
        return False
    space.update([w ^ z for w in space])
    return True

def torsion_factors(e, j):
    return [e[j]-t if i != j else prod(e[j]-s for s in e if s != t)
            for i, t in enumerate(e)]

def local_class(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v ^= 1
    if p == 2:
        return v | {1: 0, 7: 2, 5: 4, 3: 6}[n % 8]
    return v | (2 if pow(n % p, (p-1)//2, p) != 1 else 0)

def local_image(e, p):
    # For split cubic E, |E(Q_p)/2E(Q_p)| is 8 at 2 and 4 otherwise.
    w = 3 if p == 2 else 2
    target = 1 << w
    image = {0}
    def add(f):
        c = [local_class(t, p) for t in f]
        if c[0] ^ c[1] ^ c[2] == 0:
            extend(image, c[0] | (c[1] << w))
    for j in range(3):
        add(torsion_factors(e, j))
    for den in (1, p):
        for k in range(32):
            for root in e:
                for u in range(1, max(p, 8)+1):
                    if len(image) == target:
                        return image, w
                    n = root*den**2 + u*p**k
                    f = [n-t*den**2 for t in e]
                    if all(f):
                        add(f)
    assert len(image) == target, (e, p, image)
    return image, w

def kernel_cut(basis, row):
    hit = [i for i, z in enumerate(basis) if (row & z).bit_count() % 2]
    if hit:
        pivot = basis[hit[0]]
        for i in hit[1:]:
            basis[i] ^= pivot
        basis.pop(hit[0])

for B in Bs:
    if len(B) == 3:
        roots = B
    else:
        r = B[0]
        K = prod(r-d for d in B[1:])
        roots = [-K//(r-d) for d in B[1:]]
    c = min(roots)
    g = gcd(*(t-c for t in roots))
    h = prod(int(p)**(int(v)//2) for p, v in factorint(g).items())
    e = sorted((t-c)//h**2 for t in roots)
    diffs = [b-a for a, b in combinations(e, 2)]
    primes = sorted({2}.union(*(factorint(t) for t in diffs)))
    primes = list(map(int, primes))
    # Kummer coordinates x-e[0], x-e[1]. The first is positive over R.
    gens = [(p, 1) for p in primes] + [(1, p) for p in [-1]+primes]
    basis = [1 << i for i in range(len(gens))]
    for p in primes:
        image, w = local_image(e, p)
        cols = [local_class(a, p) | (local_class(b, p) << w) for a,b in gens]
        for s in range(1, 1 << (2*w)):
            if all((s & z).bit_count() % 2 == 0 for z in image):
                row = sum(((s & z).bit_count() % 2) << i for i,z in enumerate(cols))
                kernel_cut(basis, row)
    selmer = {0}
    for b in basis:
        extend(selmer, b)
    def encode(a, b):
        z = (1 << len(primes)) if b < 0 else 0
        assert a > 0
        for offset, t in [(0,a), (len(primes)+1,abs(b))]:
            for i,p in enumerate(primes):
                while t % p == 0:
                    t //= p
                    z ^= 1 << (offset+i)
            assert isqrt(t)**2 == t
        return z
    known = {0}
    witnesses = []
    for j in range(3):
        f = torsion_factors(e, j)
        z = encode(*f[:2])
        assert z in selmer
        if extend(known, z):
            witnesses.append(str(e[j]))
    def square(t):
        return t >= 0 and isqrt(t)**2 == t
    classes = []
    for z in sorted(selmer):
        b0 = prod(a for i,(a,b) in enumerate(gens) if (z >> i) & 1)
        b1 = prod(b for i,(a,b) in enumerate(gens) if (z >> i) & 1)
        classes.append((b0, b1, z))
    for b0,b1,z in classes:
        if z in known:
            continue
        b2 = b0*b1//gcd(b0, b1)**2
        found = False
        for v in range(1, 25):
            for u in range(1, 1201):
                n = b0*u*u
                f1, f2 = n-e[1]*v*v, n-e[2]*v*v
                if f1 and f2 and square(b1*f1) and square(b2*f2):
                    assert square(n*f1*f2)
                    assert encode(n, f1) == z
                    extend(known, z)
                    witnesses.append(str(Fraction(n, v*v)))
                    found = True
                    break
            if found:
                break
    lo = max(0, len(known).bit_length()-1-2)
    hi = len(basis)-2
    print("B", B, "normalized roots", e, "shift,scale", (c,h),
          "rank bounds", (lo,hi), "independent Kummer witness x", witnesses,
          "unrepresented classes", [(a,b) for a,b,z in classes if z not in known],
          flush=True)
```
