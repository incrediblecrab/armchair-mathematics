```python
from collections import Counter, defaultdict
from itertools import product
import numpy as np
from sympy import primerange

def center_sets(p):
    I = {i*i % p for i in range(p)}
    n = next(i for i in range(2, p) if i not in I)
    def B(c):
        return sorted({(r * pow(c, -1, p))**2 % p
                       for r in range(1, (p+1)//2)
                       if (c+r) % p in I and (c-r) % p in I})
    return n, B(1), B(n)

def matching(p, B, coeff):
    d, a, h = coeff
    fibers = defaultdict(list)
    for x in B:
        fibers[x*(d+x*(a+h*x)) % p].append(x)
    if any(len(v) % 2 for v in fibers.values()):
        return None
    assert all(len(v) == 2 for v in fibers.values())
    return tuple(sorted(map(tuple, fibers.values())))

def square_tests(p, B):
    # Coefficients in ascending degree, constant term zero, leading term monic.
    hits = []
    for d in range(p):
        if matching(p, B, (d, 1, 0)) is not None:
            hits.append((d, 1, 0))
    assert matching(p, B, (1, 0, 0)) is None

    # A passing monic cubic pairs b with a unique t. For f=x^3+a*x^2+d*x,
    # this forces d=-(b^2+b*t+t^2+a*(b+t)). All other d fail immediately.
    member = np.zeros(p, dtype=bool)
    member[B] = True
    b = B[0]
    t = np.array(B[1:], dtype=np.int64)[None, :]
    root = np.full(p, -1, dtype=np.int64)
    x = np.arange((p+1)//2, dtype=np.int64)
    root[x*x % p] = x
    inv2 = (p+1)//2
    for start in range(0, p, 96):
        av = np.arange(start, min(start+96, p), dtype=np.int64)[:, None]
        third = (-av-b-t) % p
        i, j = np.nonzero(~member[third] | (third == b) | (third == t))
        a, t0 = av[i, 0], t[0, j]
        d = -(b*b+b*t0+t0*t0+a*(b+t0)) % p
        for u in B[1:]:
            if not len(a):
                break
            if len(a) <= 5:
                break  # cheaper to check the remaining candidates directly
            s = root[(a*a-2*u*a-3*u*u-4*d) % p]
            y = ((-a-u+s)*inv2) % p
            z = (-a-u-y) % p
            one = member[y] & (y != u)
            two = member[z] & (z != u) & (s != 0)
            good = (s >= 0) & (one ^ two)
            a, d = a[good], d[good]
        for A, D in zip(a.tolist(), d.tolist()):
            f = (D, A, 1)
            if matching(p, B, f) is not None:
                hits.append(f)
    assert len(set(hits)) == len(hits)
    return sorted(hits)

primes = [p for p in primerange(79, 4944) if p % 16 == 15]
patterns = Counter()
both = []
total = 0
for p in primes:
    n, R, N = center_sets(p)
    assert len(R) == len(N) == (p+1)//8
    results = [square_tests(p, B) for B in (R, N)]
    if p == 79:
        for B, H in zip((R, N), results):
            polys = [(1,0,0)] + [(d,1,0) for d in range(p)]
            polys += [(d,a,1) for d,a in product(range(p), repeat=2)]
            assert H == sorted(f for f in polys if matching(p, B, f) is not None)
        print("p=79; nonresidue, B_res, B_nonres:", n, R, N)
        print("p=79; passing (linear,quadratic,cubic coefficients):", results)
    key = tuple((sum(h == 0 for d,a,h in H), sum(h == 1 for d,a,h in H))
                for H in results)
    patterns[key] += 1
    total += 2*(p*p+p+1)
    if all(results):
        both.append(p)
        print("BOTH PASS", p, "representatives", (1,n), "polynomials", results)
        for B, H in zip((R,N), results):
            print("matchings on normalized squared radii:",
                  [(f, matching(p,B,f)) for f in H])
print("prime count, endpoints, normalized polynomials covered:",
      len(primes), (primes[0],primes[-1]), total)
print("((quadratics,cubics) residue, (quadratics,cubics) nonresidue) -> prime count:",
      sorted(patterns.items()))
print("primes requiring characteristic-zero matching tests:", both)
```
