```python
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb

@cache
def gaussian(n, d, q):
    if d < 0 or d > n:
        return 0
    if d == 0 or d == n:
        return 1
    return gaussian(n-1, d-1, q) + q**d * gaussian(n-1, d, q)

def gamma(n, j, q, punctured):
    # Proper flags of the rank-six truncation. Puncturing deletes exactly
    # one rank-one core flat; all higher-dimensional subspaces still span.
    def flag(mask):
        states = {(0, 0): 1}
        for r in range(1, 6):
            if not mask & (1 << (r-1)):
                continue
            nxt = {}
            for d in range(max(0, r-j), min(n, r)+1):
                f = r-d
                count = 0
                for (u, s), m in states.items():
                    if u <= d and s <= f:
                        extensions = gaussian(n-u, d-u, q) - int(punctured and u == 0 and d == 1)
                        count += m * extensions * comb(j-s, f-s)
                nxt[d, f] = count
            states = nxt
        return sum(states.values())
    beta = [flag(mask) for mask in range(32)]
    for bit in (1, 2, 4, 8, 16):
        for mask in range(32):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    return tuple(sum(beta[31 ^ s] for s in range(16)
                     if not (s & (s << 1)) and s.bit_count() == i)
                 for i in range(3))

def measure(a, b, c):
    return b*b - 4*a*c, Fraction(b*b, 4*a*c)

def retain(store, key, result):
    if key not in store or result < store[key]:
        store[key] = result

overall = {}
total = 0
for q in (2, 3, 4):
    line = gamma(2, 4, q, False)
    plane = gamma(3, 3, q, False)
    assert line == (q, 37*q+15, 76*q+60)
    assert plane == (q**3, 22*q**3+15*q*(q+1), 28*q**3+48*q*(q+1)+12)
    u, v, w = plane
    if q == 2:
        a, b, c = (x - 64*y for x, y in zip(gamma(6, 3, q, True), plane))
        assert (a, 5*a+b, 10*a+3*b+c) == (153714, 2474027, 8296708)
    for j in (4, 8, 16):
        if j > q**3:
            continue
        triples = comb(j, 3)
        quads = {tuple(sorted((a, b, c, a^b^c))) for a,b,c in combinations(range(j), 3)}
        assert all(len(set(Q)) == 4 for Q in quads) and 4*len(quads) == triples
        L = q**4 + q**2
        base = gamma(6, j, q, True)
        row = {}
        pairs = 0
        for ell in range(L * len(quads) + 1):
            h = (ell + L - 1) // L
            K = q**6 * (triples - 4*h)
            pairs += K+1
            A, B, C = (x-ell*y for x,y in zip(base,line))
            assert min(A-u*K, B-v*K, C-w*K) > 0
            # The derivative of D is linear. So is that of the ratio
            # after dropping its strictly positive factor.
            U = u*C+w*A
            d0, d1 = 4*U-2*B*v, 2*(v*v-4*u*w)
            r0, r1 = B*U-2*v*A*C, v*U-2*B*u*w
            candidates = {0, K}
            if K >= 1:
                candidates.add(1)  # also optimize restricted to strictly mixed
            for z0, z1 in ((d0, d1), (r0, r1)):
                if z1:
                    k0 = (-z0)//z1
                    candidates.update(k for k in (k0, k0+1) if 0 <= k <= K)
            for k in candidates:
                abc = A-u*k, B-v*k, C-w*k
                D, R = measure(*abc)
                loc = (q, j, ell, k)
                retain(row, "D", (D, loc, abc))
                retain(row, "ratio", (R, loc, abc))
                if not k:
                    retain(row, "line-only", (R, loc, abc))
                if not ell:
                    retain(row, "plane-only", (R, loc, abc))
                if ell and k:
                    retain(row, "strictly-mixed", (R, loc, abc))
        total += pairs
        for key, result in row.items():
            retain(overall, key, result)
        print("q,j", (q,j), "base", base, "pairs", pairs, "min D", row["D"][:2],
              "min ratio", str(row["ratio"][0]), "at", row["ratio"][1][2:],
              "beats axes", tuple(row["ratio"][0] < row[key][0] for key in ("line-only","plane-only")))
print("TOTAL", total)
for key, (value, loc, abc) in overall.items():
    print(key, str(value), "at (q,j,ell,k)", loc, "gamma", abc)
```
