```python
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec
from math import gcd, isqrt
from shutil import which
from sympy import divisors

print("Executables:", {s: which(s) for s in ("gp", "sage", "mwrank", "Magma", "ecm", "gcc")})
print("Python modules:", {s: find_spec(s) is not None for s in
                          ("cypari2", "sage", "gmpy2", "flint", "cython", "numba")})
print("Libraries:", {s: find_library(s) for s in ("pari", "gmp", "flint", "ec")})

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

D = [d for d in range(1, 31) if all(d % (t*t) for t in range(2, isqrt(d)+1))]
bench = [(j, isqrt(1+24*j)) for j in range(70) if sq(1+24*j)]
print("Squareclasses:", D, "first-triple curves:", len(D)*55)
print("Benchmark (index, root):", bench)

# Exhaust all first-triple square points X=(p/v)^2 for v<=128,
# without a numerator cutoff: (z-p)(z+p)=d*i*v^2.
first = joined = separated = 0
curves = set()
best_hist = Counter()
best_by_d = Counter()
examples = {}
for d in D:
    for v in range(1, 129):
        q = d*v*v
        candidates = set()
        for i in range(1, 11):
            n = q*i
            for u in divisors(n):
                w = n//u
                if u >= w:
                    break
                if (w-u) % 2 == 0:
                    p = (w-u)//2
                    if gcd(p, v) == 1:
                        candidates.add(p)
        for p in candidates:
            a = p*p
            h = [j for j in range(1, 12) if sq(a+j*q)]
            if len(h) < 2:
                continue
            first += 1
            curves.update((d, i, k) for t, k in enumerate(h) for i in h[:t])
            k = h[1]  # Earliest first-triple end leaves all possible windows available.
            hits = [j for j in range(k-69, 70) if sq(a+j*q)]
            pos = [j for j in hits if a+j*q > 0]
            # For a given second start its two nearest successors suffice.
            spans = [(e, g) for e, f, g in zip(pos, pos[1:], pos[2:])
                     if e != 0 and g-e <= 13]
            starts = set()
            sep = False
            for e, g in spans:
                lo, hi = max(k, g)-69, min(0, e)
                if lo <= hi:
                    starts.update(range(lo, hi+1))
                    sep |= (g <= 0 or e >= k)
            if not starts:
                continue
            joined += 1
            separated += sep
            m, s = max((sum(s <= j < s+70 for j in hits), s) for s in starts)
            best_hist[m] += 1
            best_by_d[d] = max(best_by_d[d], m)
            if m not in examples or (q, abs(a+s*q)) < examples[m][:2]:
                examples[m] = (q, abs(a+s*q), a+s*q,
                               [(j-s, isqrt(a+j*q)) for j in hits if s <= j < s+70])
print("v<=128 distinct (d,v,p): first, joined, joined with nonoverlapping interiors:",
      first, joined, separated)
print("Curves with a first triple:", len(curves))
print("Joined anchors by best containing-window count:", sorted(best_hist.items()))
print("Best by squareclass:", sorted(best_by_d.items()))
print("Top example (q, |initial term|, initial term, index/root pairs):",
      examples[max(examples)])
```
