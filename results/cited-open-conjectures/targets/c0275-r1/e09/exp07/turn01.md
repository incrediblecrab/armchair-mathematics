```python
from itertools import combinations
from functools import lru_cache
from math import comb
from collections import Counter
from hashlib import sha256

word = "+++++++++++++---------++----++++++--+---+--++------+---++++++---+------+++---+++++++"
R = range(1, 10)
E = range(1, 13)
g, a, b, h = 9, 10, 11, 12
bit = lambda i: 1 << (i - 1)
mask = lambda J: sum(map(bit, J))
U, G, H = mask(E), bit(g), bit(h)
I = U ^ G
ringel = dict(zip(combinations(R, 3), (1 if c == "+" else -1 for c in word), strict=True))

def alt(D, J):
    if len(set(J)) != len(J):
        return 0
    inv = sum(x > y for i, x in enumerate(J) for y in J[i+1:])
    return (-1 if inv % 2 else 1) * D[tuple(sorted(J))]

# In the fourth coordinate a=y and b=y-g. Thus (i,j,a,b)
# has the sign of (i,j,g,a), and (i,j,k,a/b) has sign chi_R(i,j,k).
product = {}
for J in combinations(range(1, 12), 4):
    old = tuple(x for x in J if x <= g)
    product[J] = (ringel[old] if len(old) == 3 else
                  alt(ringel, old + (g,)) if len(old) == 2 else 0)

cut = dict(product)
for J in combinations(range(1, 12), 3):
    signs = (alt(product, J + (x,)) for x in (1, 2, a, g))
    cut[J + (h,)] = next((s for s in signs if s), 0)

def gp_check(D, labels, rank):
    count = 0
    for J in combinations(labels, rank - 2):
        for i, j, k, l in combinations([x for x in labels if x not in J], 4):
            ch = lambda u, v: alt(D, J + (u, v))
            terms = {ch(i,j)*ch(k,l), -ch(i,k)*ch(j,l), ch(i,l)*ch(j,k)}
            assert terms == {0} or {-1, 1} <= terms, (J, i, j, k, l, terms)
            count += 1
    return count

print("three-term GP checks (Ringel, cut):", gp_check(ringel, R, 3),
      gp_check(cut, E, 4), flush=True)

bases = [mask(J) for J, s in cut.items() if s]
rank = [max((s & B).bit_count() for B in bases) for s in range(U+1)]

def subs(s):
    v = s
    while True:
        yield v
        if not v:
            return
        v = (v - 1) & s

def bits(s):
    while s:
        e = s & -s
        yield e
        s ^= e

S, T = mask(range(1, 9)), bit(a) | bit(b)
def direction(s):
    return rank[s | G] - 1

for s in subs(I):
    base_rank = min(2, (s & S).bit_count()) + int(bool(s & T))
    assert direction(s) == min(3, base_rank + int(bool(s & H)))
    assert rank[s] == min(s.bit_count(), direction(s) + 1)

def covectors(D, labels, r):
    atoms = set()
    for J in combinations(labels, r-1):
        signs = [(bit(i), alt(D, J + (i,))) for i in labels]
        p = sum(e for e, v in signs if v > 0)
        n = sum(e for e, v in signs if v < 0)
        if p | n:
            atoms.update(((p,n), (n,p)))
    faces = {(0,0)}
    queue = [(0,0)]
    for p, n in queue:
        for i, j in atoms:
            if (p & j) or (n & i):
                continue
            f = (p | i, n | j)
            if f not in faces:
                faces.add(f)
                queue.append(f)
    return faces

def minor(C, keep, contract=0):
    return {(p & keep, n & keep) for p,n in C if not ((p | n) & contract)}

C = covectors(cut, E, 4)
CR = covectors(ringel, R, 3)
assert minor(C, mask(R)) == CR
feasible = [(p,n) for p,n in C if p & G]
assert all(rank[z] == z.bit_count() for p,n in feasible for z in [U ^ (p | n)])
print("Ringel restriction: identical on all", len(CR), "covectors")
print("feasible faces by dimension:",
      sorted(Counter(3-rank[U ^ (p | n)] for p,n in feasible).items()))

def bounded(C, universe):
    infinity = [(i,j) for i,j in C if (i | j) and not ((i | j) & G)]
    topes = sorted(p for p,n in C if (p & G) and (p | n) == universe)
    return [p for p in topes if not any(not ((i & ~p) or (j & p)) for i,j in infinity)]

B = bounded(C, U)
del_count = len(bounded(minor(C, U ^ H), U ^ H))
con_count = len(bounded(minor(C, U ^ H, H), U ^ H))
print("bounded (deletion, contraction, cut):", del_count, con_count, len(B), flush=True)
assert del_count + con_count == len(B)

def flats(s, rk):
    return sorted((v for v in subs(s) if all(rk(v | e) > rk(v) for e in bits(s ^ v))),
                  key=int.bit_count)

def characteristic(s, rk):
    coeff = [0] * (rk(s) + 1)
    if any(rk(e) == 0 for e in bits(s)):
        return coeff
    mu = {}
    for F in flats(s, rk):
        mu[F] = -sum(m for A,m in mu.items() if (A & F) == A) if F else 1
        coeff[rk(s)-rk(F)] += mu[F]
    return coeff

factors = Counter()
for K in flats(I, direction):
    if K == I or any(direction(K ^ e) < direction(K) for e in bits(K)):
        continue
    L = I ^ K
    c = characteristic(L, lambda x: direction(x | K) - direction(K))
    u = characteristic(K, lambda x: x.bit_count() - direction(K) + direction(K ^ x))
    beta = (-1)**(len(c)-2) * sum(i*v for i,v in enumerate(c))
    mu_dual = (-1)**(len(u)-1) * u[0]
    print("proper cyclic flat", tuple(i for i in E if bit(i) & K),
          "complement size, beta, dual mu+:", L.bit_count(), beta, mu_dual)
    factors[L.bit_count()] += beta * mu_dual

# Every feasible face below a bounded tope is bounded. Count each one
# in every ordered pair of bounded topes containing it.
N = len(B)
counts = [[[0]*4 for _ in B] for _ in B]
for p,n in feasible:
    k = 3 - rank[U ^ (p | n)]
    incident = [i for i,P in enumerate(B) if not ((p & ~P) or (n & P))]
    for i in incident:
        for j in incident:
            counts[i][j][k] += 1

patterns, template = {}, []
for i,P in enumerate(B):
    row = []
    for j,Q in enumerate(B):
        d = (P ^ Q).bit_count()
        coeff = [0]*7
        for k,m in enumerate(counts[i][j]):
            if m:
                assert d + 2*k <= 6
                for l in range(k+1):
                    coeff[d+2*l] += (-1)**(d+k-l) * m * comb(k,l)
        key = tuple(coeff)
        row.append(patterns.setdefault(key, len(patterns)))
    template.append(row)
assert all(template[i][j] == template[j][i] for i in range(N) for j in range(i))
polys = list(patterns)
print("matrix size, nonzero ordered entries, distinct entry polynomials:",
      N, sum(any(polys[x]) for row in template for x in row), len(polys), flush=True)

def determinant(A):
    # Symmetric fraction-free Bareiss; retain only the upper triangle.
    n = len(A)
    M = [r[:] for r in A]
    prev = 1
    for k in range(n-1):
        row = M[k]
        p = row[k]
        if not p:
            from sympy.polys.matrices import DomainMatrix
            from sympy import Matrix
            return int(DomainMatrix.from_Matrix(Matrix(A)).det())
        for i in range(k+1, n):
            ri, s = M[i], row[i]
            for j in range(i, n):
                ri[j] = (p*ri[j] - s*row[j]) // prev
        prev = p
    return M[-1][-1]

# S(-q) is S(q) conjugated by diag((-1)^popcount(P)), so det is
# a polynomial in t=q^2, of degree at most 3N by the entry bound.
degree = max(3*N, sum((n-1)*e for n,e in factors.items()))
digest = sha256()
for q in range(degree+1):
    t = q*q
    vals = [sum(v*q**i for i,v in enumerate(poly)) for poly in polys]
    actual = determinant([[vals[x] for x in row] for row in template])
    expected = 1
    for n,e in factors.items():
        expected *= sum(t**i for i in range(n))**e
    if actual != expected:
        print("COUNTEREXAMPLE q =", q, "face determinant =", actual, "flat product =", expected)
        break
    digest.update(f"{actual}\n".encode("ascii"))
    if q <= 2:
        print("q =", q, "det =", actual, flush=True)
else:
    print("Exact polynomial identity:", sorted(factors.items()),
          "; all", degree+1, "integer evaluations agree; last q =", degree)
    print("SHA256 of decimal determinants, each followed by LF:", digest.hexdigest())
```
