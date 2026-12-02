```python
from math import factorial
from time import monotonic
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which

print("accelerators:", {m: find_spec(m) is not None for m in ("flint", "gmpy2", "numba")},
      "gmp:", find_library("gmp"), "c++:", which("c++"), flush=True)

def moments(nmax, a):
    C, E = [0], [0]
    for n in range(1, nmax + 1):
        c, e = 1, 0
        for h in range(1, n):
            f = h*a + n-h
            c, e = f*c, f*e + c
        C.append(c)
        E.append(e)
    return C, E

def layer_value(k, p, q, C, E):
    # Bareiss over Z[t]/(t^2) on A+t(B-vw^T).
    M = [[C[p+q+i+j] for j in range(k)] for i in range(k)]
    T = [[E[p+q+i+j] - C[p+i]*C[q+j] for j in range(k)] for i in range(k)]
    prev, dprev = 1, 0
    for h in range(k-1):
        piv, dpiv = M[h][h], T[h][h]
        assert piv != 0
        for i in range(h+1, k):
            for j in range(h+1, k):
                m = (piv*M[i][j] - M[i][h]*M[h][j]) // prev
                t = (dpiv*M[i][j] + piv*T[i][j] - T[i][h]*M[h][j]
                     - M[i][h]*T[h][j] - dprev*m) // prev
                M[i][j], T[i][j] = m, t
        prev, dprev = piv, dpiv
    return T[-1][-1]

def interpolate(values):
    diff, newton, fact = values[:], [], 1
    for j in range(len(values)):
        if j:
            fact *= j
        c, rem = divmod(diff[0], fact)
        assert not rem
        newton.append(c)
        diff = [b-a for a,b in zip(diff, diff[1:])]
    poly = [newton[-1]]
    for j in range(len(newton)-2, -1, -1):
        poly = [newton[j]-j*poly[0]] + [
            a-j*b for a,b in zip(poly, poly[1:])
        ] + [poly[-1]]
    return poly

def run(lo, hi):
    start = monotonic()
    for r in range(lo, hi+1):
        k = r-1
        counts = [0, 0, 0]
        split_counts = [0, 0]  # principal, unequal gaps
        smallest = None
        for s in sorted({2, 4, 8, 2*r}):
            d = k*(s+k-1)-r
            vals = [[] for _ in range(s//2)]
            for a in range(d+1):
                C, E = moments(s+2*k-2, a)
                for p, v in enumerate(vals, 1):
                    v.append(layer_value(k, p, s-p, C, E))
            for p, v in enumerate(vals, 1):
                q = s-p
                co = interpolate(v)
                assert co == co[::-1] and sum(co) == v[1]
                split_counts[p != q] += 1
                if r == 3 and (p,q) in ((1,1),(1,3),(2,2)):
                    print("control", (r,p,q), "ascending a coefficients:", co)
                for u, c in enumerate(co):
                    counts[(c > 0) - (c < 0) + 1] += 1
                    if c > 0 and (smallest is None or c < smallest[0]):
                        smallest = (c,p,q,u,d-u)
                    if c < 0:
                        print("CANDIDATE", "I", (0,*range(p,p+k)), "J", (0,*range(q,q+k)),
                              "(x,a,b) exponents", (r,u,d-u), "coefficient", c, flush=True)
                        return
        print("r", r, "principal/unequal", split_counts, "negative/zero/positive", counts,
              "min positive (value,p,q,u,v)", smallest, "elapsed", round(monotonic()-start,2),
              flush=True)

run(3, 8)
```
