```python
from math import factorial
from time import monotonic
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which
from itertools import permutations
from bisect import bisect_left

print("Arithmetic backends:", {s: bool(find_spec(s)) for s in ("flint", "gmpy2", "numba")},
      {s: find_library(s) for s in ("flint", "gmp")}, "C++:", which("c++"), flush=True)

def scan_small(N):
    start = monotonic()
    J = N
    H = N + J
    fac = [factorial(i) for i in range(H + 1)]
    conv, toda = [], []
    row = [1]
    for n in range(H + 1):
        conv.append([x*x for x in row])
        # Pair i and n+1-i in F_j (z F'_j)' - z (F'_j)^2.
        toda.append([(row[i] - (row[i-1] if i else 0))**2
                     for i in range((n+2)//2)])
        row = [a+b for a,b in zip([0]+row, row+[0])]

    brute = {}
    for n in range(1, min(N, 8)+1):
        for w in permutations(range(n)):
            tails = []
            for x in w:
                i = bisect_left(tails, x)
                if i == len(tails):
                    tails.append(x)
                else:
                    tails[i] = x
            key = n, len(tails)
            brute[key] = brute.get(key, 0) + 1

    prev, cur = [1]+[0]*H, [1]*(H+1)
    masses = [[a-b for a,b in zip(cur[:N+1],prev)]]
    checked = band = zero = 0
    best = None
    for j in range(1, J):
        # Entries are (n!)^2 [z^n]F. Division by F_{j-1}
        # is triangular since its constant coefficient is 1.
        nxt = fac[:j+2]
        for n in range(j+2, len(cur)-1):
            t = sum(v*cur[i]*cur[n+1-i] for i,v in enumerate(toda[n]))
            if j > 1:
                t -= sum(conv[n][i]*prev[i]*nxt[n-i] for i in range(1,n+1))
            nxt.append(t)
        mass = [a-b for a,b in zip(nxt[:N+1],cur)]
        assert all(mass[n] == brute.get((n,j+1),0) for n in range(1,min(8,N)+1))
        assert mass[j+1] == 1
        masses.append(mass)
        if len(masses) == 3:
            L,M,R = masses
            for n in range(j+1,N+1):
                lr = L[n]*R[n]
                d = M[n]*M[n] - lr
                assert lr > 0
                checked += 1
                if d < 0:
                    print("NEGATIVE",n,j,L[n],M[n],R[n],d,flush=True)
                    return
                zero += d == 0
                if 4*n <= j*j <= 15*n:
                    band += 1
                    if best is None or d*best[1] < best[0]*lr:
                        best = (d,lr,n,j)
            masses.pop(0)
        prev,cur = cur,nxt
    assert cur[:N+1] == fac[:N+1]
    d,lr,n,k = best
    print("N, checked, equalities, band, minimizer, floor(10^15*ratio), seconds:",
          N, checked, zero, band, (n,k), 10**15*d//lr, round(monotonic()-start,2))
    from fractions import Fraction
    print("Small-block exact minimum:", Fraction(d,lr))

scan_small(256)
```
