```python
from fractions import Fraction as F
from math import comb, isqrt
import sympy as sp

x, t = sp.symbols("x t")
M = 1 << 256
K = 8
R2 = sum((2 * comb(K, j) * 2**j)**2 for j in range(K + 1))
cases = [(s, int(4 * sp.totient(s) + 1)) for s in range(65, 201, 2)
         if sp.mobius(s) and sp.isprime(4 * sp.totient(s) + 1)]
cases.sort(key=lambda z: (z[0] != 85, z[0]))
print("cases", cases, "squared coefficient norm bound", R2, flush=True)

def trace(s, p):
    c = [int(a) + 1 for a in sp.cyclotomic_poly(8*s, x, polys=True).all_coeffs()]
    d = (p - 1) // 2
    assert len(c) == 2*d + 1 and c == c[::-1]
    a = [c[d]] + [0]*d
    prev, cur = [2], [0, 1]
    for j in range(1, d + 1):
        for i, v in enumerate(cur):
            a[i] += c[d-j] * v
        nxt = [0] + cur
        for i, v in enumerate(prev):
            nxt[i] -= v
        prev, cur = cur, nxt
    assert a[-2:] == [1, 2] and a[0] == 2
    assert sum(v * (-2)**i for i, v in enumerate(a)) == 2
    assert sum(v * 2**i for i, v in enumerate(a)) == p + 1
    return a  # ascending in t, descending in the reversed variable Y

def eval_pair(a, y, mod):
    f = df = 0
    for v in a:
        df, f = (df*y + f) % mod, (f*y + v) % mod
    return f, df

def lift(a):
    y = 0
    for bits in (2, 4, 8, 16, 32, 64, 128, 256):
        mod = 1 << bits
        f, df = eval_pair(a, y, mod)
        y = (y - f * pow(df, -1, mod)) % mod
    assert y % 4 == 2 and eval_pair(a, y, M)[0] == 0
    return y

def relation_basis(y):
    # All coefficient vectors b such that sum b[j]*y**j = 0 mod M.
    n = K + 1
    b = [[0]*n for _ in range(n)]
    mu = [[F(0)]*n for _ in range(n)]
    norm = [F(M*M)] + [F(1)]*K
    b[0][0] = M
    for i in range(1, n):
        b[i][0], b[i][i] = -pow(y, i, M), 1
        mu[i][0] = F(b[i][0], M)

    k = 1
    while k < n:
        for j in reversed(range(k)):
            q = round(mu[k][j])
            if q:
                b[k] = [v-q*w for v, w in zip(b[k], b[j])]
                for h in range(j):
                    mu[k][h] -= q*mu[j][h]
                mu[k][j] -= q
        m = mu[k][k-1]
        if norm[k] >= (F(3, 4)-m*m)*norm[k-1]:
            k += 1
            continue
        newnorm = norm[k] + m*m*norm[k-1]
        ratio = norm[k-1]/newnorm
        norm[k-1], norm[k] = newnorm, norm[k]*ratio
        b[k-1], b[k] = b[k], b[k-1]
        mu[k-1][:k-1], mu[k][:k-1] = mu[k][:k-1], mu[k-1][:k-1]
        mu[k][k-1] = m*ratio
        for i in range(k+1, n):
            old = mu[i][k]
            mu[i][k] = mu[i][k-1] - m*old
            mu[i][k-1] = old + mu[k][k-1]*mu[i][k]
        k = max(1, k-1)

    # Independently certify the squared Gram-Schmidt lengths using integer
    # elimination: consecutive leading Gram determinants give their ratios.
    g = [[sum(v*w for v, w in zip(r, h)) for h in b] for r in b]
    last = 1
    for i in range(n):
        pivot = g[i][i]
        assert F(pivot, last) == norm[i]
        for j in range(i+1, n):
            for h in range(i+1, n):
                g[j][h] = (pivot*g[j][h] - g[j][i]*g[i][h]) // last
        last = pivot
    assert last == M*M
    assert all(eval_pair(row[::-1], y, M)[0] == 0 for row in b)
    return b, norm

hits = []
for s, p in cases:
    a = trace(s, p)
    y = lift(a)
    if s == 85:
        print("s=85 even root mod 2^256:", hex(y), flush=True)
    b, norm = relation_basis(y)
    lower = min(norm)
    if lower > R2:
        print(s, p, "excluded by lattice; floor(min GS length) =",
              isqrt(lower.numerator // lower.denominator), flush=True)
        continue

    # A short modular relation B forces a common factor with every bounded
    # reversed H: M divides the resultant, whose Hadamard bound is < M.
    row = min(b, key=lambda r: sum(v*v for v in r))[:]
    while row[-1] == 0:
        row.pop()
    D = len(row)-1
    bound2 = sum(v*v for v in row)**K * R2**D
    assert bound2 < M*M
    Bstar = sp.Poly.from_list(row, t, domain=sp.ZZ)
    T = sp.Poly.from_list(a[::-1], t, domain=sp.ZZ)
    candidates = []
    for H, e in Bstar.factor_list()[1]:
        k = H.degree()
        h = tuple(map(int, H.all_coeffs()))
        if not (1 <= k <= K and h[0] == 2 and
                all(abs(v) <= 2*comb(k,j)*2**j for j,v in enumerate(h))):
            continue
        divides = T.rem(H).is_zero
        candidates.append((h, divides))
        if divides:
            hits.append((s, p, h))
    print(s, p, "short relation, ascending in Y:", row,
          "bounded resultant bits <=", (bound2.bit_length()+1)//2,
          "irreducible leading-2 candidates and exact divisibility:", candidates,
          flush=True)

print("EXACT DIVISORS TO ROOT-COUNT:", hits, flush=True)
```
