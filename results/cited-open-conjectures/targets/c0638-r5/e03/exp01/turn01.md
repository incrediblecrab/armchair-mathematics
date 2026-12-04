```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial
import numpy as np
from sympy import prevprime

N = 320
rows = range(193, N + 1)
fac = [factorial(i) for i in range(2*N + 1)]
der = [1, 0]
for i in range(2, N + 1):
    der.append((i - 1) * (der[-1] + der[-2]))

first, C, U = {}, {}, {}
needed = defaultdict(list)
for n in rows:
    c = [1, n - 1]
    while c[-1] > 0:
        i = len(c)
        c.append((n - i)*c[-1] - (i - 1)*c[-2])
        assert i <= n
    j = len(c) - 1
    c.append((n - j - 1)*c[-1] - j*c[-2])
    first[n], C[n] = j, c
    h = n - j
    for w in range(h - 2, h + 3):
        needed[w].append(n)
    for r in range(j - 2, j + 2):
        # r! U_r = sum_i binom(r,i) (!i) C_{r-i}^2 by (3.16).
        v = sum(comb(r, i)*der[i]*c[r-i]**2 for i in range(r + 1))
        U[n,r], rem = divmod(v, fac[r])
        assert rem == 0

W = max(needed)
H = N + W
S = {(n,w): 0 for w, ns in needed.items() for n in ns}

def mul(a, b, length, p):
    return np.convolve(a, b)[:length] % p

def inverse(a, length, p):
    assert a[0] == 1
    b = np.ones(1, dtype=np.int64)
    while len(b) < length:
        m = min(2*len(b), length)
        e = (-mul(a[:m], b, m, p)) % p
        e[0] = (e[0] + 2) % p
        b = mul(b, e, m, p)
    return b

M, p, num_primes = 1, 2**26, 0
while M <= fac[N]:
    p = int(prevprime(p))
    assert p > H and (H + 1)*(p - 1)**2 < 2**63
    invM = pow(M, -1, p)
    f = np.array([pow(fac[i], -2, p) for i in range(H + 1)], dtype=np.int64)
    prev = None
    for w in range(1, W + 1):
        assert int(f[w+1])*fac[w+1]**2 % p == (fac[w+1] - 1) % p
        if w == 2:
            for n in (193, 256, 320):
                assert int(f[n])*fac[n]**2 % p == (comb(2*n, n)//(n+1)) % p
        for n in needed.get(w, ()):
            residue = int(f[n]) * pow(fac[n], 2, p) % p
            x = S[n,w]
            S[n,w] = x + M*(((residue - x)*invM) % p)
        if w == W:
            break
        # F_{w+1} F_{w-1} = F_w (z F'_w)' - z (F'_w)^2.
        L = len(f) - 1
        ix = np.arange(1, L + 1, dtype=np.int64)
        df = (ix*f[1:]) % p
        rhs = mul(f[:L], (ix*df) % p, L, p)
        rhs[1:] = (rhs[1:] - mul(df[:-1], df[:-1], L - 1, p)) % p
        new = rhs if prev is None else mul(rhs, inverse(prev, L, p), L, p)
        prev, f = f, new
    M *= p
    num_primes += 1

assert all(0 <= x <= fac[n] for (n,w), x in S.items())
print("CRT primes, modulus bits, 320! bits:", num_primes, M.bit_length(), fac[N].bit_length())
print("first-change base widths (width:number of rows):",
      sorted(Counter(n - first[n] for n in rows).items()))

def sign(x):
    return (x > 0) - (x < 0)

results = []
for n in rows:
    j, c = first[n], C[n]
    for offset in (0, 1):
        k = n - j + offset
        r = n - k
        lo, mid, hi = (S[n,w] - S[n,w-1] for w in (k-1, k, k+1))
        ul, um, uh = (U[n,a] for a in (r+1, r, r-1))
        assert 0 < lo <= ul and 0 < mid <= um and 0 < hi <= uh
        D = mid*mid - lo*hi
        DU = um*um - ul*uh
        a_sign = sign((r+1)*c[r]**4 - r*(c[r-1]*c[r+1])**2)
        results.append(dict(n=n, k=k, j=j, offset=offset, D=D, DU=DU,
                            signs=(a_sign, sign(DU), sign(D)),
                            R=Fraction(mid*mid, lo*hi), RU=Fraction(um*um, ul*uh),
                            over=Fraction(um-mid, um), triple=(lo,mid,hi)))

scale = 10**12
def show(label, x):
    print(label, "(n,j,k)", (x["n"], x["j"], x["k"]), "signs(A,U,P)", x["signs"],
          "floors 10^12*(R_U,R_P,(U-P)/U)", tuple(int(scale*x[v]) for v in ("RU","R","over")),
          "|D| bit length", abs(x["D"]).bit_length())

for offset in (0, 1):
    group = [x for x in results if x["offset"] == offset]
    print("offset", offset, "sign counts (A,U,P)", sorted(Counter(x["signs"] for x in group).items()))
    print("offset", offset, "sign counts D-DU", sorted(Counter(sign(x["D"]-x["DU"]) for x in group).items()))
    show("smallest actual ratio", min(group, key=lambda x:x["R"]))
    show("largest actual ratio", max(group, key=lambda x:x["R"]))
    show("smallest U ratio", min(group, key=lambda x:x["RU"]))
    show("largest U ratio", max(group, key=lambda x:x["RU"]))
    for s in sorted({x["signs"] for x in group}):
        show("first of sign pattern", next(x for x in group if x["signs"] == s))

bad = [x for x in results if x["D"] < 0]
print("tested, strict positive, zero, negative:", len(results),
      sum(x["D"] > 0 for x in results), sum(x["D"] == 0 for x in results), len(bad))
if bad:
    x = bad[0]
    n, k = x["n"], x["k"]
    print("COUNTEREXAMPLE n,j,k:", n, x["j"], k)
    print("S[k-2:k+2]:", [S[n,w] for w in range(k-2,k+2)])
    print("P triple:", x["triple"])
    print("signed gap:", x["D"])
```
