```python
from functools import cache
from itertools import product
import sympy as sp

def plane(q):
    pts = [v for v in product(range(q), repeat=3)
           if next((a for a in v if a), 0) == 1]
    assert pts[0] == (0, 0, 1)
    lines = [sum(1 << i for i, v in enumerate(pts)
                 if sum(a*b for a, b in zip(u, v)) % q == 0) for u in pts]
    marked = sum(1 << i for i, v in enumerate(pts) if v[2] == 0)
    ranks = [s.bit_count() if s.bit_count() <= 1 else
             2 if any((s & L) == s for L in lines) else 3
             for s in range(1 << len(pts))]
    return len(pts), marked, ranks

s1, L1, R1 = plane(2)
s2, L2local, R2 = plane(3)
shift = s1 - 1
L2 = L2local << shift  # p has local bit 0 and is not on L2
oldsize = s1 + s2 - 1
oldmask = (1 << oldsize) - 1

@cache
def oldrank(S):
    A = S & ((1 << s1) - 1)
    B = ((S >> shift) & ~1) | (S & 1)
    return R1[A] + R2[B] - int(R1[A] == R1[A | 1] and R2[B] == R2[B | 1])

@cache
def ranked(S, k, l):
    return min(oldrank(S) + k + l, oldrank(S | L1) + l,
               oldrank(S | L2) + k, oldrank(S | L1 | L2))

def compute(m, n):
    new1 = ((1 << m) - 1) << oldsize
    new2 = ((1 << n) - 1) << (oldsize + m)
    E = oldmask | new1 | new2

    def rank(S):
        return ranked(S & oldmask, min(2, (S & new1).bit_count()),
                      min(2, (S & new2).bit_count()))

    levels = [{0}]
    for r in range(5):
        nxt = set()
        for F in levels[-1]:
            remaining = E ^ F
            while remaining:
                e = remaining & -remaining
                S = F | e
                assert rank(S) == r + 1
                added = e
                scan = remaining ^ e
                while scan:
                    u = scan & -scan
                    scan ^= u
                    if rank(S | u) == r + 1:
                        added |= u
                nxt.add(F | added)
                remaining ^= added
        levels.append(nxt)
    assert levels[5] == {E}

    # For rank gap j, solve C H* = A with C_j=(-1)^j(1+...+x^j), A_j=(-x)^j.
    # Separately count flags by their internal rank sets for Theorem 4.9.
    H = {E: (1,)}
    flags = {E: {0: 1}}
    for r in reversed(range(5)):
        for F in levels[r]:
            d = 5-r
            h = [0] * (d+1)
            h[d] = (-1)**d
            f = {0: 1}
            for s in range(r+1, 6):
                j = s-r
                for W in levels[s]:
                    if (F & W) != F:
                        continue
                    for i, v in enumerate(H[W]):
                        z = (-1)**j * v
                        for k in range(j+1):
                            h[i+k] -= z
                    if s < 5:
                        bit = 1 << (s-1)
                        for mask, count in flags[W].items():
                            key = mask | bit
                            f[key] = f.get(key, 0) + count
            assert h.pop() == 0
            H[F] = tuple(h)
            flags[F] = f
    f = flags[0]
    def beta(J):
        return sum((-1)**((J ^ I).bit_count()) * v for I, v in f.items() if I & J == I)
    a, b, c = beta(15), beta(14) + beta(13) + beta(11), beta(10)
    assert H[0] == (a, 4*a+b, 6*a+2*b+c, 4*a+b, a)
    print("m,n", (m,n), "flats by rank", tuple(map(len, levels)),
          "G ascending", (a,b,c), "H* ascending", H[0])
    if (m,n) == (2,2):
        print("flag counts in bitmask order 0..15:", [f[i] for i in range(16)])
    return sp.Matrix([a,b,c])

g00, g10, g01, g11 = [compute(m,n) for m,n in ((2,2),(3,2),(2,3),(3,3))]
u, h, t = sp.symbols("u h t")
coeff = [g00, g10-g00, g01-g00, g11-g10-g01+g00]
a,b,c = g00 + u*coeff[1] + h*coeff[2] + u*h*coeff[3]
assert sp.Matrix([a,b,c]).subs({u:2,h:3}) == compute(4,5)
D = sp.Poly(b*b-4*a*c, h,u)
print("G triples for 1, m-2, n-2, (m-2)(n-2):", [tuple(v) for v in coeff])
print("D_U, K, D_V rows; columns 1,u,u^2:",
      [[D.coeff_monomial(h**i*u**j) for j in range(3)] for i in range(3)])
print("G(-1) for the same four basis terms:", [v[0]-v[1]+v[2] for v in coeff])
```
