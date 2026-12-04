```python
from math import isqrt
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec
from sympy import primerange

print("exact integer backends:", {s: bool(find_spec(s)) for s in ("gmpy2", "flint")},
      "libgmp:", find_library("gmp"))

def add(P, Q, A, B, p):
    if P is None or Q is None:
        return Q if P is None else P
    x, y = P
    X, Y = Q
    if x == X:
        if (y + Y) % p == 0:
            return None
        m = (3*x*x + 2*A*x + B) * pow(2*y, -1, p) % p
    else:
        m = (Y-y) * pow(X-x, -1, p) % p
    z = (m*m - A - x - X) % p
    return z, (m*(x-z)-y) % p

for name, c, e, f, a3 in (("E1", 8, 4, 2, 49), ("E2", 21, 7, 3, 1)):
    seed = (0, 1, c//e, c//f)
    d = max(seed)
    lo, hi = d-221, 221
    full = (1 << (hi-lo+1))-1
    seedmask = sum(1 << (n-lo) for n in seed)
    windows = {N: [(s, ((1 << N)-1) << (s-lo)) for s in range(d-N+1, 1)]
               for N in (57, 222)}
    def best(mask, N):
        return max(((mask & w).bit_count(), s) for s, w in windows[N])

    controlhits = [n for n in range(lo, hi+1)
                   if a3+120*n >= 0 and isqrt(a3+120*n)**2 == a3+120*n]
    controlmask = sum(1 << (n-lo) for n in controlhits)
    for N in windows:
        count, start = best(controlmask, N)
        print(name, "k=3 exact (a_at_seed,q) =", (a3,120), "N =", N,
              "max =", count, "start =", start,
              "offsets =", [n for n in controlhits if start <= n < start+N])

    A, B = c+e+f, c*e+c*f+e*f
    common = dict.fromkeys(range(1, 2050, 2), full)
    for p in primerange(5, 4000):
        if c*(c-e)*(c-f)*(e-f) % p == 0:
            continue
        qr = {j*j % p for j in range(p)}
        invc = pow(c, -1, p)
        masks = {0: full}
        P = (0, c % p)
        step = add(P, P, A, B, p)
        for k in range(1, max(common)+1, 2):
            if k in common and common[k] != seedmask and P is not None:
                t = P[0]*invc % p
                if t not in masks:
                    masks[t] = sum(1 << (n-lo) for n in range(lo, hi+1)
                                   if (1+n*t) % p in qr)
                common[k] &= masks[t]
                assert common[k] & seedmask == seedmask
            P = add(P, step, A, B, p)
        if p == 47:
            original = {N: {k for k,m in common.items()
                            if best(m, N)[0] >= target}
                        for N,target in ((57,13),(222,25))}
            union = original[57] | original[222]
            print(name, "p<=47 survivor counts (57,222,both,union):",
                  len(original[57]), len(original[222]),
                  len(original[57] & original[222]), len(union))
            assert 1 in union and 3 not in union
            common = {k: common[k] for k in union if k != 1}
        if p > 47:
            unresolved = {k: m for k,m in common.items() if m != seedmask}
            if p in (97, 199, 397) or not unresolved:
                print(name, "through prime", p, "multipliers with any nonseed offset:",
                      len(unresolved))
            if not unresolved:
                break
    for N in windows:
        print(name, "N =", N, "post-47 survivor modular upper bounds, excluding k=1:",
              sorted(Counter(best(common[k], N)[0]
                             for k in original[N] if k != 1).items()))
    if unresolved:
        print(name, "residual offsets:",
              [(k, [n for n in range(lo, hi+1)
                    if n not in seed and (m >> (n-lo)) & 1])
               for k,m in sorted(unresolved.items())])
```
