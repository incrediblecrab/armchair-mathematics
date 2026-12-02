```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, prod
import sympy as s
from sympy.polys.rings import ring

R, p, q, x = ring("p,q,x", s.ZZ)
counts = [Counter() for _ in range(4)]
for w in permutations(range(1, 8)):
    asc = {k for k in range(6) if w[k] < w[k+1]}
    if 5 in asc or any(k+1 in asc for k in asc):
        continue
    i = sum(b < a <= 3 for k, a in enumerate(w) for b in w[k+1:])
    j = sum(4 <= b < a for k, a in enumerate(w) for b in w[k+1:])
    counts[len(asc)][i, j] += 1

g = [sum((c*p**i*q**j for (i,j), c in row.items()), R.zero) for row in counts]
H = sum(g[k]*x**k*(1+x)**(6-2*k) for k in range(4))

# Independent symbolic computation of -bar(K)^(-1) on the product lattice.
@cache
def gaussian(n, k, which):
    if k == 0 or k == n:
        return R.one
    t = (p, q)[which]
    return gaussian(n-1, k-1, which) + t**k*gaussian(n-1, k, which)

@cache
def reduced_kernel(i, j):
    # The sign-twisted reverse characteristic kernel is the product
    # of these factors; its first factor is x-1 for every nonempty interval.
    factors = [p**h*x-1 for h in range(i)] + [q**h*x-1 for h in range(j)]
    assert factors[0] == x-1
    return prod(factors[1:], start=R.one)

@cache
def incidence(a, b):
    if a+b == 0:
        return R.one
    return sum(gaussian(a,i,0)*gaussian(b,j,1)*reduced_kernel(i,j)*incidence(a-i,b-j)
               for i in range(a+1) for j in range(b+1) if i+j)

assert H == incidence(3, 4)
d, c, b, a = g
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
A = [[0]*25 for _ in range(13)]
for (i,j,k), v in D.items():
    assert k == 0 and i <= 12 and j <= 24
    A[i][j] = int(v)
print("symbolic incidence identity verified")
print("G(1,1,z), ascending coefficients:", [sum(row.values()) for row in counts])
print("[p^3 q^6] G:", [row[3,6] for row in counts], "corner of D:", A[12][24])

def gamma_at(P, Q):
    return [sum(c*P**i*Q**j for (i,j),c in row.items()) for row in counts]

def disc_at(P, Q):
    return sum(A[i][j]*P**i*Q**j for i in range(13) for j in range(25))

print("G(2,2,z), D(2,2):", gamma_at(2,2), disc_at(2,2))

@cache
def shift_stats(N):
    B = [[sum(comb(i,r)*N**(i-r)*A[i][j] for i in range(r,13))
          for j in range(25)] for r in range(13)]
    T = [(sum(comb(j,t)*N**(j-t)*B[r][j] for j in range(t,25)), r, t)
         for r in range(13) for t in range(25)]
    return min(T), sum(v < 0 for v,r,t in T), sum(v == 0 for v,r,t in T)

for n in (0,1,2):
    print("shift", n, "(minimum and exponent, #negative, #zero):", shift_stats(n))
lo, hi = -1, 0
while shift_stats(hi)[0][0] <= 0:
    lo, hi = hi, max(1, 2*hi)
while hi-lo > 1:
    mid = (lo+hi)//2
    if shift_stats(mid)[0][0] > 0:
        hi = mid
    else:
        lo = mid
N = hi
print("least nonnegative strictly positive shift:", N, shift_stats(N))

t = s.Symbol("t")
def prime_power(n):
    return n >= 2 and len(s.factorint(n)) == 1

def strip(fixed, n):
    if fixed == "p":
        coeff = [sum(A[i][j]*n**i for i in range(13)) for j in range(25)]
    else:
        coeff = [sum(A[i][j]*n**j for j in range(25)) for i in range(13)]
    f = s.Poly.from_list(coeff[::-1], t, domain=s.ZZ)
    if f.is_zero:
        print("identically zero discriminant on strip", fixed, n)
        return
    boxes = f.intervals(inf=2, eps=s.Rational(1,4))
    print("strip", fixed, n, "D(2) =", f.eval(2), "root isolators >=2:", boxes)
    cuts = {2}
    for (l,r), mult in boxes:
        for endpoint in (l,r):
            k = int(s.floor(endpoint))
            cuts.update(v for v in (k,k+1) if v >= 2)
    cuts = sorted(cuts)
    for L, stop in zip(cuts, cuts[1:] + [None]):
        if f.eval(L) >= 0:
            continue
        U = int(s.nextprime(L)) if stop is None else min(stop-1, int(s.nextprime(L)))
        m = next((v for v in range(L,U+1) if prime_power(v)), None)
        print("negative integer range:", L, None if stop is None else stop-1, "prime-power witness:", m)
        if m is not None:
            P,Q = (n,m) if fixed == "p" else (m,n)
            G = gamma_at(P,Q)
            h = s.Poly(sum(G[k]*t**k*(1+t)**(6-2*k) for k in range(4)), t)
            assert disc_at(P,Q) < 0
            print("COUNTEREXAMPLE p,q:", P,Q, "gamma:", G, "H ascending:", h.all_coeffs()[::-1],
                  "discriminant of gamma:", disc_at(P,Q))
            return P,Q

small = [n for n in range(2,N) if prime_power(n)]
print("prime powers below N:", small)
hits = [w for n in small for fixed in ("p","q") if (w := strip(fixed,n)) is not None]
print("family decision:", hits if hits else "no counterexample")
```
