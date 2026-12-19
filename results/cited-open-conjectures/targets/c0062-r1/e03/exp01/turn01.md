```python
from functools import cache
from collections import Counter
from math import factorial, prod
from time import monotonic

try:
    from gmpy2 import mpz as Integer
except ImportError:
    Integer = int

# Exact Kronecker substitution. The coefficient bounds checked below certify
# polynomial identities, not just identities at one evaluation point.
BITS = 144
T = Integer(1) << BITS
MASK = T - 1

def coefficients(v):
    out = []
    while v:
        a = v & MASK
        if 2*a >= T:
            a -= T
        out.append(int(a))
        v = (v-a) >> BITS
    return out

@cache
def parts(n):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(1, n+1)
                 for p in parts(n-a) if not p or p[0] <= a)

@cache
def conjugate(p):
    return tuple(sum(a >= j for a in p) for j in range(1, max(p, default=0)+1))

@cache
def nstat(p):
    return sum(i*a for i, a in enumerate(p))

@cache
def dominates(p, u):
    return all(sum(p[:j]) >= sum(u[:j]) for j in range(1, len(u)+1))

@cache
def hooks(p):
    c = conjugate(p)
    return tuple((a-1-j, c[j]-1-i) for i, a in enumerate(p) for j in range(a))

@cache
def qint(a):
    return (T**a-1)//(T-1)

@cache
def char(p, rho):
    if not rho:
        return int(not p)
    m, r = len(p), rho[0]
    beta = tuple(a+m-1-i for i, a in enumerate(p))
    total = 0
    for b in beta:
        z = b-r
        if z < 0 or z in beta:
            continue
        moved = sorted((z if x == b else x for x in beta), reverse=True)
        nu = tuple(a for i, x in enumerate(moved) if (a := x-m+1+i) > 0)
        sign = (-1)**sum(z < x < b for x in beta)
        total += sign*char(nu, rho[1:])
    return total

@cache
def gaussian(a, b):
    if not 0 <= b <= a:
        return 0
    if b == 0 or b == a:
        return 1
    return gaussian(a-1, b-1) + (gaussian(a-1, b) << (BITS*b))

@cache
def strips(p, r):
    ans = []
    for u in parts(sum(p)+r):
        if len(p) > len(u) or any(
            x-(p[i] if i < len(p) else 0) not in (0, 1)
            for i, x in enumerate(u)
        ):
            continue
        v, w = conjugate(u)+(0,), conjugate(p)
        weight = prod(gaussian(a-v[i+1], a-(w[i] if i < len(w) else 0))
                      for i, a in enumerate(v[:-1]))
        assert weight
        ans.append((u, weight))
    return ans

@cache
def elementary(cols):
    # e_cols in P(0)=Schur and in P(T), using (6.5)-(6.6).
    if not cols:
        return {(): (1, 1)}
    ans = {}
    for p, (a, b) in elementary(cols[:-1]).items():
        for u, weight in strips(p, cols[-1]):
            x, y = ans.get(u, (0, 0))
            ans[u] = (x+a, y+b*weight)
    return ans

def kostka(L):
    # E(T)=E(0)K(T), with unit lower triangular E(0).
    K = []
    for i, p in enumerate(L):
        e = elementary(conjugate(p))
        row = [e.get(u, (0, 0))[1] for u in L]
        assert e[p] == (1, 1)
        for h in range(i):
            c = e.get(L[h], (0, 0))[0]
            if c:
                for j in range(h+1):
                    row[j] -= c*K[h][j]
        assert row[i] == 1
        assert all(not x or dominates(p, u) for u, x in zip(L, row))
        K.append(row)
    return K

def run(n, k, L, X, sizes, K):
    m, f = len(L), factorial(n)
    # G is n! times the stated Gram matrix, so its entries are in Z[t].
    w = [s*prod(sum(T**(a*h) for h in range(k)) for a in rho)
         for s, rho in zip(sizes, L)]
    G = [[0]*m for _ in L]
    for i in range(m):
        v = [(r, x*w[r]) for r, x in enumerate(X[i]) if x]
        for j in range(i+1):
            G[i][j] = G[j][i] = sum(y*X[j][r] for r, y in v)

    H = []
    pairs = slots = positive = gaps = monic_at_bound = maxdeg = 0
    sample = None
    for i, p in enumerate(L):
        hks = hooks(p)
        fs = [k*a+l+1 for a, l in hks]
        F = prod(qint(x) for x in fs)
        assert 2*prod(fs) < T
        # S: normalized integral-form Schur row. H[j] = S_j G.
        # Back substitution enforces orthogonality to every preceding row.
        S = {i: F}
        for j in reversed(range(i)):
            num = -sum(x*H[j][h] for h, x in S.items())
            x, rem = divmod(num, H[j][j])
            assert rem == 0, ("nonexact division", n, k, p, L[j])
            if x:
                assert dominates(p, L[j])
                S[j] = x
        sg = [sum(x*G[h][j] for h, x in S.items()) for j in range(m)]
        assert not any(sg[:i])
        assert sg[i] == f*prod(qint(k*(a+1)+l) for a, l in hks)

        # Verify the unpacked candidate S symbolically: each coefficient of
        # (S G)_j is bounded by height * n! * k^n (character orthogonality).
        # A polynomial with coefficients of absolute value < T evaluating
        # to zero at T vanishes identically, by successive reduction mod T.
        height = 0
        for x in S.values():
            c = coefficients(x)
            assert len(c)-1 <= k*nstat(conjugate(p))+nstat(p)
            height += max(map(abs, c))
        assert 2*height*f*k**n < T, ("increase BITS", n, k, p)
        H.append(sg)

        # K_{h,j} has nonnegative coefficients summing to at most n!.
        # Thus height*n! < T/2 certifies every unpacked digit of S K.
        for j in range(i):
            u = L[j]
            if not dominates(p, u):
                continue
            A = sum(x*K[h][j] for h, x in S.items() if h >= j)
            c = coefficients(A)
            D = k*nstat(conjugate(p)) + nstat(u)
            assert len(c) <= D+1
            for d, a in enumerate(c):
                if a < 0:
                    print("NEGATIVE", p, u, k, d, a, "full coefficients", c, flush=True)
                    raise SystemExit
            pairs += 1
            slots += D+1
            nz = sum(a > 0 for a in c)
            positive += nz
            if nz:
                first = next(d for d, a in enumerate(c) if a)
                gaps += len(c)-first-nz
            monic_at_bound += int(len(c) == D+1 and c[-1] == 1)
            maxdeg = max(maxdeg, D)
            if p == (3, 2, 1) and u == (2, 2, 1, 1) and k == 3:
                sample = c
    if sample is not None:
        print("sample (3,2,1) -> (2,2,1,1), k=3, ascending coefficients:", sample)
    return pairs, slots, positive, gaps, monic_at_bound, maxdeg

start = monotonic()
totals = [0]*5
print("n k pairs degree-slots positive-coefficients interior-zeros monic-at-D largest-D", flush=True)
for n in range(1, 13):
    L = parts(n)
    X = [[char(p, r) for r in L] for p in L]
    sizes = [factorial(n)//prod(a**b*factorial(b) for a, b in Counter(r).items()) for r in L]
    assert all(sum(a*b*s for a, b, s in zip(x, y, sizes)) == factorial(n)*int(i == j)
               for i, x in enumerate(X) for j, y in enumerate(X[:i+1]))
    K = kostka(L)
    for k in (2, 3, 4):
        result = run(n, k, L, X, sizes, K)
        print(n, k, *result, flush=True)
        totals = [a+b for a, b in zip(totals, result[:5])]
print("COMPLETE totals:", *totals, "elapsed seconds:", round(monotonic()-start, 2))
```
