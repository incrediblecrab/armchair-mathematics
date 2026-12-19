```python
from itertools import permutations, accumulate
from functools import cache
from math import comb
from sympy.polys.rings import ring
from sympy import ZZ

R, q, t = ring("q,t", ZZ)
Z = R.zero
sources = [(5, 2, 1), (4, 3, 1)]
N = 6  # maximum length of an eligible target

def partitions(n, cap):
    if n == 0:
        yield ()
    for j in range(min(n, cap), 0, -1):
        for p in partitions(n-j, j):
            yield (j,) + p

parts = [p for p in partitions(8, 8) if len(p) <= N]
def pad(p):
    return p + (0,) * (N-len(p))

def dominates(p, r):
    return all(x >= y for x, y in zip(accumulate(pad(p)), accumulate(pad(r))))

def hooks(p):
    v = R.one
    for i, row in enumerate(p):
        for j in range(row):
            v *= 1 - q**(row-j-1) * t**(1+sum(h > j for h in p[i+1:]))
    return v

delta = tuple(range(N-1, -1, -1))
weights = [[q**a * t**e for e in delta] for a in range(9)]
def eigen(alpha):
    return sum((weights[a][i] for i, a in enumerate(alpha)), Z)

# Alternant straightening gives both m_rho and D_1 m_rho in the Schur
# basis. The latter weights each orbit term by sum_i q^alpha_i t^(N-1-i).
trans = {}
for rho in parts:
    col = {}
    for alpha in set(permutations(pad(rho))):
        gamma = tuple(a+b for a, b in zip(alpha, delta))
        if len(set(gamma)) < N:
            continue
        sign = (-1)**sum(x < y for i, x in enumerate(gamma) for y in gamma[i+1:])
        beta = tuple(x-y for x, y in zip(sorted(gamma, reverse=True), delta) if x != y)
        h, g = col.get(beta, (0, Z))
        col[beta] = h+sign, g+sign*eigen(alpha)
    assert col[rho] == (1, eigen(pad(rho)))
    trans[rho] = col

def schur_J(lam):
    E = eigen(pad(lam))
    rhs, S = {}, {}
    for rho in parts:
        if not dominates(lam, rho):
            continue
        m = hooks(lam) if rho == lam else rhs.get(rho, Z).exquo(E-eigen(pad(rho)))
        for nu, (h, g) in trans[rho].items():
            S[nu] = S.get(nu, Z) + h*m
            if nu != rho:
                rhs[nu] = rhs.get(nu, Z) + m*(g-h*E)
    return S

def charge(word):
    total = 0
    while word:
        used = set()
        last, idx, letter = -1, 0, 1
        while letter in word:
            hits = [i for i, a in enumerate(word) if a == letter]
            pos = next((i for i in hits if i > last), hits[0])
            idx += int(pos < last)
            total += idx
            used.add(pos)
            last, letter = pos, letter+1
        word = [a for i, a in enumerate(word) if i not in used]
    return total

@cache
def kostka(nu, mu):
    if not dominates(nu, mu):
        return Z
    cells = [(r, c) for r, h in enumerate(nu) for c in range(h)]
    T, remaining, hist = {}, list(mu), {}
    def fill(j):
        if j == len(cells):
            w = [T[r, c] for r, h in enumerate(nu) for c in reversed(range(h))]
            u = charge(w)
            hist[u] = hist.get(u, 0)+1
            return
        r, c = cells[j]
        lo = max(T.get((r, c-1), 1), 1+T.get((r-1, c), 0))
        for a in range(lo, len(mu)+1):
            if remaining[a-1]:
                T[r, c] = a
                remaining[a-1] -= 1
                fill(j+1)
                remaining[a-1] += 1
    fill(0)
    return sum((v*t**u for u, v in hist.items()), Z)

def diagonal(F):
    return sum((int(c)*t**(a+b) for (a, b), c in F.items()), Z)

def diffs(seq):
    out = []
    while seq:
        out.append(seq[0])
        seq = [b-a for a, b in zip(seq, seq[1:])]
    return out

def test(lam, mu, A):
    terms = sorted((a, b, int(c)) for (a, b), c in A.items())
    if not terms:
        print(lam, mu, "identically zero")
        return
    I = max(a for a, b, c in terms)
    B = max(b for a, b, c in terms)

    def witness(k, d, value):
        summands = [(a, b, c, comb(d-k*a-b+7, 7))
                    for a, b, c in terms if k*a+b <= d]
        assert sum(c*v for a, b, c, v in summands) == value < 0
        print("NEGATIVE", lam, mu, "k,d,value =", k, d, value,
              "summands (a,b,A_ab,binomial) =", summands, flush=True)
        raise SystemExit

    @cache
    def quotient(k):
        D = max(k*a+b for a, b, c in terms)
        v = [0]*(D+9)
        for a, b, c in terms:
            v[k*a+b] += c
        for _ in range(8):
            v = list(accumulate(v))
        assert not any(v[max(0, D-7):]), ("nonpolynomial", lam, mu, k)
        return v

    def coefficient(k, d):
        if k <= B+32:
            v = quotient(k)
            return v[d] if 0 <= d < len(v) else 0
        return sum(c*comb(d-k*a-b+7, 7) for a, b, c in terms if k*a+b <= d)

    for k in range(1, max(8, B+2)+1):
        for d, v in enumerate(quotient(k)):
            if v < 0:
                witness(k, d, v)

    # In a band the active terms are fixed, so degree in k is at most 7.
    # Nonnegative forward differences certify the whole integer half-line.
    bands = shiftmax = 0
    for i in range(I+1):
        for s in range(-1, B+2):
            if i == 0 and s < 0:
                continue
            k0 = B+3
            f = diffs([coefficient(k, k*i+s) for k in range(k0, k0+8)])
            k = k0
            while min(f) < 0:
                if f[0] < 0:
                    witness(k, k*i+s, f[0])
                f = [a+b for a, b in zip(f, f[1:])] + f[-1:]
                k += 1
            shiftmax = max(shiftmax, k-k0)
            bands += 1

    # Same hypothesis, including the gaps: use the bivariate Newton basis.
    # k=B+1+u+v, d=ki+B+u; precisely the layers a<=i contribute.
    bad_gaps = []
    for i in range(I):
        grid = []
        for u in range(8):
            row = []
            for v in range(8):
                k = B+1+u+v
                d = k*i+B+u
                value = coefficient(k, d)
                if value < 0:
                    witness(k, d, value)
                row.append(value)
            grid.append(diffs(row))
        mixed = [x for col in zip(*grid) for x in diffs(list(col))]
        if min(mixed) < 0:
            bad_gaps.append((i, min(mixed)))
    print("pair", lam, mu, "deg(q,t)", (I,B), "terms", len(terms),
          "bands", bands, "max Newton shift", shiftmax,
          "uncertified gaps", bad_gaps, "[t^55] at k=11", coefficient(11,55),
          flush=True)

for lam in sources:
    S = schur_J(lam)
    for mu in parts:
        if len(mu) < 4 or mu[0] < 3 or not dominates(lam, mu):
            continue
        # (2.11): pair the Schur coordinates of J and Q'_mu.
        A = sum((v*kostka(nu, mu) for nu, v in S.items() if v), Z)
        assert diagonal(A) == diagonal(hooks(lam))*kostka(lam, mu)
        if (lam, mu) == ((5,2,1), (5,1,1,1)):
            check = q*(1-t)**4*(1+t)*(1+t+t**2)
            for a, b in [(4,3),(3,2),(2,1),(1,1)]:
                check *= 1-q**a*t**b
            assert A == check
        test(lam, mu, A)
print("DONE", flush=True)
```
