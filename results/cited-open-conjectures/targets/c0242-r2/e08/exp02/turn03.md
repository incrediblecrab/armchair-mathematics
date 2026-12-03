```python
from math import comb, isqrt

# At a hit, A=B=0 implies 2(v-u)(v+u) C_v = u^2 C_0.
# Clearing factorials gives
# 2(v-u)(v+u) prod(m-v+1,...,m) = u^2 prod(m+1,...,m+v).
# If m >= 3v, Sylvester-Schur's theorem supplies a prime > 2v
# in these 2v consecutive integers, all > 2v. It divides exactly
# one term and neither coefficient, contradicting this equality.

# For v <= m < 3v:
# C_v/C_0 = prod_{j=1}^v (m-v+j)/(m+j) < (3/4)^v,
# whereas a hit needs C_v/C_0 >= 2/(v^2-4) > 2/v^2.
# v^2*(3/4)^v < 2 for v >= 18, by an exact base case and induction:
# at v=18+t, 4v^2-3(v+1)^2 = t^2+30t+213.
print("v=18 base: 18^2*3^18, 2*4^18 =", 18**2*3**18, 2*4**18)
assert 18**2*3**18 < 2*4**18
print("induction polynomial coefficients, descending:", (1, 30, 213))

counts, outer_hits, hits = [], [], []
for v in range(4, 18, 2):
    tested = outer = both = 0
    for m in range(v, 3*v):
        c0, cv = comb(2*m, m), comb(2*m, m-v)
        for u in range(2, v, 2):
            cu = comb(2*m, m-u)
            A, B = c0-2*cu+2*cv, u*u*cu-v*v*cv
            H = 2*(v-u)*(v+u)*cv-u*u*c0
            assert H == -u*u*A-2*B
            tested += 1
            if H == 0:
                outer += 1
                outer_hits.append((m,u,v,A,B))
            if A == B == 0:
                both += 1
                n = 2*m+1
                jumps = (m-v,m-u,m,m+u,m+v)
                F = [sum(b < k for b in jumps) % 2 for k in range(n+1)]
                moments = [sum((-1)**k*comb(n,k)*k**j*F[k]
                               for k in range(n+1)) for j in range(5)]
                assert moments[:4] == [0]*4 and moments[4] != 0
                hits.append((n,jumps,moments))
    counts.append((v,tested,outer,both))
print("(v, triples tested, outer identity hits, simultaneous hits):", counts)
print("totals:", tuple(map(sum,zip(*(r[1:] for r in counts)))))
print("outer identity hits (m,u,v,A,B):", outer_hits)
print("counterexamples (n,jumps,exact profile moments):", hits)

# Concrete prime obstruction at the previously certified index-8 bracket.
from sympy import nextprime
u, v, m = 2*932979, 2*1957811, 7993998113453
ell = int(nextprime(m+1))
assert all(ell % j for j in range(2,isqrt(ell)+1))
assert ell > 2*v and m+1 < ell <= m+v
assert (2*(v-u)*(v+u)*u*u) % ell != 0
print("index-8 bracket: prime in the right product at both m and m+1:",
      ell, "offset from m:", ell-m, "2v:", 2*v)
```
