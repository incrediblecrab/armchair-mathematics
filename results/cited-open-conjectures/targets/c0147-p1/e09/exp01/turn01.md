```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate, permutations, product
from math import comb, factorial
import numpy as np
from sympy import prevprime, primitive_root

mu = (11, 9, 4)
lam = (3,) * 8
n = sum(mu)
cells = [(r-j, sum(x >= j for x in mu[i+1:]))
         for i, r in enumerate(mu) for j in range(1, r+1)]
A = sum(a for a, l in cells)
B = sum(l+1 for a, l in cells)
shape = (A+1, B+1)
parts = [(a, b, n-a-b)
         for a in range(n, mu[0]-1, -1) for b in range(min(a, n-a), -1, -1)
         if 0 <= n-a-b <= min(b, mu[2])]
assert parts[-1] == mu

# Cauchy: F/c'_mu is the P_mu(Y) coefficient of s_lam[Y(1-t)/(1-q)]
# in three variables Y. Dual Jacobi-Trudi uses only e_6,...,e_10.
# E_j=e_j[(1-t)/(1-q)], and each matrix entry for a Y monomial is a
# product of three E's. Compile the signed determinant before evaluation.
weights = {v: Counter() for v in parts}
splits = {r: [(a, b, r-a-b) for a in range(r+1) for b in range(r-a+1)]
          for r in range(6, 11)}
for p in permutations(range(3)):
    sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
    rows = [8-i+p[i] for i in range(3)]
    for x, y, z in product(*(splits[r] for r in rows)):
        v = tuple(i+j+k for i, j, k in zip(x, y, z))
        if v in weights:
            weights[v][tuple(sorted(i for i in x+y+z if i))] += sign
keys = sorted({key for row in weights.values() for key, c in row.items() if c})
C = np.array([[weights[v][key] for key in keys] for v in parts], dtype=np.int64)

# The upper monomial-to-P solve uses exactly the two horizontal strips in
# a three-letter tableau after its first row of identical letters.
@lru_cache(None)
def strip(outer, inner):
    fac = Counter()
    for i, r in enumerate(inner):
        if r == outer[i]:
            continue
        for j in range(1, r+1):
            h = sum(u >= j for u in inner)
            if h != sum(u >= j for u in outer):
                continue
            l = h-i-1
            a, b = r-j, outer[i]-j
            for key, e in [((a, l+1), 1), ((b+1, l), 1),
                           ((a+1, l), -1), ((b, l+1), -1)]:
                fac[key] += e
    return tuple(sorted((a, l, e) for (a, l), e in fac.items() if e))

chains = []
for i, v in enumerate(parts):
    row = []
    for h, u in enumerate(parts[:i]):
        terms = []
        for j in range(u[2], u[1]+1):
            m = (v[0]+v[1]-j, j, 0)
            if u[0] >= m[0] >= u[1] and m[0] >= v[0] >= m[1]:
                terms.append((strip(u, m), strip(m, (v[0], 0, 0))))
        if terms:
            row.append((h, terms))
    chains.append(row)

def inverse_vandermonde(xs, p):
    poly = [1]
    for x in xs:
        out = [0]*(len(poly)+1)
        for i, c in enumerate(poly):
            out[i] = (out[i]-x*c) % p
            out[i+1] = (out[i+1]+c) % p
        poly = out
    cols = []
    for x in xs:
        quot = [1]
        for c in poly[-2:0:-1]:
            quot.append((c+x*quot[-1]) % p)
        quot.reverse()
        den = sum(c*pow(x, i, p) for i, c in enumerate(quot)) % p
        inv = pow(den, -1, p)
        cols.append([c*inv % p for c in quot])
    return np.array(cols, dtype=np.int64).T

def recover_mod(p):
    g = int(primitive_root(p))
    I = np.arange(1, A+2, dtype=np.int64)[:, None]
    J = np.arange(1, B+2, dtype=np.int64)[None, :]
    limit = (n+1)*(A+1)+4*(B+1)
    assert limit < p-1
    powers = [pow(g, i, p) for i in range(limit+1)]
    gp = np.array(powers, dtype=np.int64)
    fp = (1-gp) % p
    ip = np.array([0]+[pow((1-x) % p, -1, p) for x in powers[1:]], dtype=np.int64)

    @lru_cache(None)
    def factor(a, l, inv=False):
        assert a+l > 0
        return (ip if inv else fp)[a*I+l*J]

    one = np.ones(shape, dtype=np.int64)
    E = [one]
    for j in range(1, 11):
        E.append((E[-1]*((gp[(j-1)*I]-gp[J]) % p) % p)*factor(j, 0, True) % p)
    basis = []
    for key in keys:
        v = one
        for j in key:
            v = v*E[j] % p
        basis.append(v.ravel())
    assert int(np.max(np.sum(abs(C), axis=1)))*p < 2**63
    rhs = ((C @ np.array(basis)) % p).reshape(len(parts), *shape)

    @lru_cache(1024)
    def psi(desc):
        v = one
        for a, l, e in desc:
            f = factor(a, l, e < 0)
            for _ in range(abs(e)):
                v = v*f % p
        return v

    coeff = []
    for i, row in enumerate(chains):
        v = rhs[i].copy()
        for h, ts in row:
            w = np.zeros(shape, dtype=np.int64)
            for f, b in ts:
                w += psi(f)*psi(b) % p
            v = (v-coeff[h]*(w % p)) % p
        coeff.append(v)
    val = coeff[-1]
    for a, l in cells:
        val = val*factor(a+1, l) % p
    L = inverse_vandermonde(powers[1:A+2], p)
    R = inverse_vandermonde(powers[1:B+2], p)
    assert max(shape)*p*p < 2**63
    return (((L @ val) % p) @ R.T) % p

# Eq. (2.5) bounds the bidegree by (A,B). In eight variables it has
# at most 16^24 signed fillings; extracting via the 8-variable alternant
# bounds every integer coefficient by 8! * 16^24. Thus CRT is exact.
bound = factorial(len(lam))*(2*len(lam))**n
mod, crt = 1, [0]*((A+1)*(B+1))
p = 2**26
while mod <= 2*bound:
    p = int(prevprime(p))
    vals = recover_mod(p).ravel().tolist()
    inv = pow(mod, -1, p)
    crt = [x+mod*((y-x)*inv % p) for x, y in zip(crt, vals)]
    mod *= p
F = np.array([x if 2*x <= mod else x-mod for x in crt], dtype=object).reshape(shape)
assert max(map(abs, F.flat)) <= bound
assert np.array_equal(F, (-1)**n*F[::-1, ::-1])

# Independent Pieri count: K_(lambda',mu') via horizontal strips.
target = (8, 8, 8)
sub = [(a,b,c) for a in range(9) for b in range(a+1) for c in range(b+1)]
tab = {(0,0,0): 1}
for j in range(1, mu[0]+1):
    r = sum(x >= j for x in mu)
    tab = {v: w for v in sub if
           (w := sum(c for u,c in tab.items() if sum(v)-sum(u) == r
                     and v[0] >= u[0] >= v[1] >= u[1] >= v[2] >= u[2]))}
M = tab[target]
main = [M]
for _, l in cells:
    s = l+1
    main = [x-y for x,y in zip(main+[0]*s, [0]*s+main)]
assert F.sum(axis=0).tolist() == main
low = F[:, 0].tolist()
assert min(low) >= 0 and sum(low) == M
# [q^r t^i]G = sum_{a>r} [q^a t^i]F.
G = F[:0:-1].cumsum(axis=0)[::-1]
H = sum(map(abs, G.flat))
print("n,A,B,M,nonzero_F,nonzero_G,norm_G:", n,A,B,M,np.count_nonzero(F),
      np.count_nonzero(G),H)
print("F(q,0):", [(a,c) for a,c in enumerate(low) if c])

def criterion(k):
    mid = (B*k+A-n)//2
    return (mid <= B*k-n-(k-1)
            and M*comb(k+n-2,n-1) > H*comb(mid+n-2,n-2))

# Within each parity, the log derivative of the binomial ratio is
# >= 23/(k+22)-22/k > 0 for k>484 (here A-n=73).
first_good = []
for parity in range(2):
    k0 = 486+parity
    if criterion(k0):
        first_good.append(k0)
        continue
    lo, hi = 0, 1
    while not criterion(k0+2*hi):
        hi *= 2
    while hi-lo > 1:
        m = (lo+hi)//2
        if criterion(k0+2*m):
            hi = m
        else:
            lo = m
    first_good.append(k0+2*hi)
K = max(first_good)-1
print("first passing even/odd in monotone range:", first_good)
print("certified tail starts:", K, "criterion at K-1,K,K+1:",
      [criterion(j) for j in (K-1,K,K+1)])

terms = [(a,i,F[a,i]) for a in range(A+1) for i in range(B+1) if F[a,i]]
counts = Counter()
for k in range(1,129):
    D = B*k+A-n
    arr = [0]*(D+n+1)
    for a,i,c in terms:
        arr[a+k*i] += c
    for _ in range(n):
        arr = list(accumulate(arr))
    assert not any(arr[D+1:]) and arr[:D+1] == arr[D::-1]
    half = arr[:D//2+1]
    if min(half) < 0:
        d = next(d for d,c in enumerate(half) if c < 0)
        print("COUNTEREXAMPLE:", mu,lam,k,d,half[d])
        break
    counts["positive"] += sum(c > 0 for c in half)
    counts["zero"] += half.count(0)
    if k <= 5 or k == 128:
        nz = [d for d,c in enumerate(half) if c]
        print("k, support endpoints, first coefficient:", k,
              (nz[0],D-nz[0],half[nz[0]]) if nz else "zero")
print("finite scan through midpoint:", dict(counts))
```
