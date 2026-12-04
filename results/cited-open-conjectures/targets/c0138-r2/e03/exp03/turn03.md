```python
from math import gcd, isqrt
from fractions import Fraction
from time import monotonic
from sympy import integer_nthroot

# Extend to an uncapped search by splitting at k=K. This run covers k>K;
# the small-k complement can be traversed by exact convergent enumeration.
Q, K, T = 2**18, 2**23, 3
start = monotonic()
def root(n, s):
    return int(integer_nthroot(n, s)[0])

# R < q^4/(d^3 k^(8/5)). Thus R >= 1/3 and k>K require
# d^15 K^8 < 3^5 q^20. Also d^3<q^4 even for k=2, since 3^5<2^8.
def limit(q):
    return root(((T**5)*q**20 - 1) // K**8, 15)

L = limit(Q)
spf = list(range(L + 1))
for r in range(2, isqrt(L) + 1):
    if spf[r] == r:
        for j in range(r*r, L+1, r):
            if spf[j] == j:
                spf[j] = r

phi = list(range(Q+1))
for r in range(2, Q+1):
    if phi[r] == r:
        for j in range(r, Q+1, r):
            phi[j] -= phi[j] // r

# Previous runs already cover all defects through q=3072 and the
# indicated prefix thereafter. Count only newly tested unit defects.
print("Q,K,T,max d:", Q,K,T,L, flush=True)
for lo, hi, previous in [(3073,32768,1024), (32769,65536,256),
                         (65537,131072,256), (131073,Q,256)]:
    nq = units = short = lifted = retained = 0
    best = None
    for q in range(lo, hi+1, 2):
        ph = phi[q]
        if q % 5 == 0 or ph % 5 == 0:
            continue
        lim = limit(q)
        if lim <= previous:
            continue
        nq += 1
        m = q*q
        e = pow(5, -1, q*ph)
        cap = root(2*T*q**12, 8)
        assert cap < m
        # The unique root modulo q^2 is the reduction of the requested
        # inverse root modulo q^5. Since p<=cap<q^2, only it can win.
        roots = [0]*(lim+1)
        roots[1] = 1
        for d in range(2, lim+1):
            r = spf[d]
            if r == d:
                p = 0 if q % r == 0 else pow(d, e, m)
            else:
                p = roots[r]*roots[d//r] % m
            roots[d] = p
            if not p or d <= previous:
                continue
            units += 1
            if not q < p <= cap or gcd(d,p) != 1:
                continue
            short += 1
            k, rem = divmod(p**5-d, q**5)
            if rem or k <= K or integer_nthroot(k,5)[1]:
                continue
            lifted += 1
            assert p == pow(d, pow(5,-1,q**4*ph), q**5)
            U = k*q**5
            P = d*p*k*q
            R = Fraction(U*U, P**3)
            assert R == Fraction(q**12, (d*p)**3*U)
            row = (R,q,d,p,k)
            if best is None or row > best:
                best = row
            if T*R >= 1:
                retained += 1
                assert (2*p*q-1)**5 < k*(2*q*q)**5 and gcd(p,k*q)==1
                print("R>=1/3 (R,q,d,p,k,M,P,M^2,P^3):",
                      *row,U,P,U*U,P**3, flush=True)
    print("band:", (lo,hi), "previous d:", previous, "max new d:",limit(hi),
          "[new q,new units,short roots,eligible q^5 lifts,R>=1/3]:",
          [nq,units,short,lifted,retained], "best lift:", best,
          "elapsed:",round(monotonic()-start,1), flush=True)
```
