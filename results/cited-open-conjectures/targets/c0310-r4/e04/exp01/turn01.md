```python
from fractions import Fraction
from importlib.util import find_spec
from ctypes.util import find_library
from math import prod, factorial
from time import monotonic

print("backends:", {m: find_spec(m) is not None for m in ("flint", "gmpy2")},
      "libgmp:", find_library("gmp"), flush=True)
start = monotonic()
V = 64
N = V + 2
# Each cofactor product has coefficient sum at most (N+1)^(2N).
width = ((2 * (N + 1)**(2*N)).bit_length() + 7) // 8
B = 1 << (8 * width)
F = [prod(h + (n+1-h)*B for h in range(1, n+1)) for n in range(N+1)]
F1 = [(n+1)**n for n in range(N+1)]
fac = [factorial(n) for n in range(N+1)]

def cofactor(u, v, i, j):
    d = u+v+i+j
    # Decode the two nonnegative products separately, before subtraction.
    x = (F[u+i]*F[v+j]).to_bytes((d+1)*width, "little")
    y = (F[v+i]*F[u+j]).to_bytes((d+1)*width, "little")
    c = [int.from_bytes(x[p:p+width], "little") - int.from_bytes(y[p:p+width], "little")
         for p in range(0, len(x), width)]
    assert min(c) > 0 and c == c[::-1]
    assert c[0] == fac[u+i]*fac[v+j] - fac[v+i]*fac[u+j]
    assert sum(c) == F1[u+i]*F1[v+j] - F1[v+i]*F1[u+j]
    return c

prefixes = finite = coeffs = noncentral = 0
max_last = (0, 0, 0)
for v in range(1, V+1):
    for u in reversed(range(v)):
        a = cofactor(u, v, 0, 1)
        b = cofactor(u, v, 0, 2)
        cofactor(u, v, 1, 2)
        den = [x+y for x, y in zip([0]+a, a+[0])]
        best = 0
        for k in range(1, len(b)):
            if b[k]*den[best] > b[best]*den[k]:
                best = k
        L = Fraction(b[best], den[best])
        mid = (len(b)-1)//2
        noncentral += b[mid]*den[best] != b[best]*den[mid]
        # Largest integer w satisfying w+3 < 2L, including integral 2L.
        last = (2*L.numerator-1)//L.denominator - 3
        count = max(0, last-v)
        prefixes += 1
        finite += count
        coeffs += count*(u+v+4) + count*(v+1+last)//2
        max_last = max(max_last, (last, u, v))
        if (u, v) in {(0,1), (7,8), (31,32), (63,64)}:
            print("prefix", (u,v), "first maximizing k", best, "L", L,
                  "finite w", (v+1,last), flush=True)
    if v in (8,16,24,32,40,48,56,64):
        print("through v", v, "prefixes", prefixes, "finite minors required", finite,
              "ordinary coefficients required", coeffs, "noncentral maxima", noncentral,
              "largest (last,u,v)", max_last, "seconds", round(monotonic()-start,2), flush=True)
```
