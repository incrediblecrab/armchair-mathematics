```python
from itertools import permutations, product, combinations
from collections import Counter, defaultdict
from hashlib import sha256
import numpy as np
from sympy import Poly, cyclotomic_poly, symbols

delta = (3, 2, 1, 0)
pairs = list(combinations(range(4), 2))
def sign(a):
    return (-1)**sum(a[i] < a[j] for i, j in pairs)
perms = [(b, sign(b)) for b in permutations(delta)]
zero = np.array([0], dtype=object)
one = np.array([1], dtype=object)

def trim(a):
    n = len(a)
    while n and not a[n-1]:
        n -= 1
    return a[:n] if n else zero

def dense(d):
    a = np.zeros(1 + max(d, default=0), dtype=object)
    for e, v in d.items():
        a[e] = int(v)
    return trim(a)

def lin(terms):
    terms = [(p, e, c) for p, e, c in terms if c]
    a = np.zeros(max((len(p)+e for p, e, c in terms), default=1), dtype=object)
    for p, e, c in terms:
        v = a[e:e+len(p)]
        if c == 1:
            v += p
        elif c == -1:
            v -= p
        else:
            v += c*p
    return trim(a)

def divrem(a, b):
    a, b = trim(a), trim(b)
    D = len(b)-1
    assert abs(b[D]) == 1
    if len(a) < len(b):
        return zero, a
    r = a.copy()
    q = np.zeros(len(a)-D, dtype=object)
    pos = [i for i in range(D) if b[i] == 1]
    neg = [i for i in range(D) if b[i] == -1]
    other = [(i, b[i]) for i in range(D) if abs(b[i]) > 1]
    for j in reversed(range(len(q))):
        z = r[j+D]*b[D]
        q[j] = z
        if z:
            for i in pos:
                r[j+i] -= z
            for i in neg:
                r[j+i] += z
            for i, v in other:
                r[j+i] -= v*z
    return trim(q), trim(r[:D])

def exact(a, b):
    q, r = divrem(a, b)
    assert not any(r), ("nonzero polynomial remainder", r[:8])
    return q

# Schur coefficients of each HL P_rho: antisymmetrize
# x^rho prod_{i<j}(x_i-t*x_j), then divide by the stabilizer t-factorial.
def hl_columns(states):
    cols = defaultdict(list)
    for rho in states:
        v = one
        for mult in Counter(rho).values():
            for j in range(2, mult+1):
                v = np.convolve(v, np.ones(j, dtype=object))
        entries = defaultdict(Counter)
        for mask in range(64):
            b = list(rho)
            for h, (i, j) in enumerate(pairs):
                b[j if mask & (1 << h) else i] += 1
            if len(set(b)) != 4:
                continue
            nu = tuple(x-y for x, y in zip(sorted(b, reverse=True), delta))
            if nu in states:
                d = mask.bit_count()
                entries[nu][d] += sign(b)*(-1)**d
        for nu, entry in entries.items():
            p = exact(dense(entry), v)
            if nu == rho:
                assert list(p) == [1]
            elif any(p):
                assert rho > nu
                cols[nu].append((rho, [(e, c) for e, c in enumerate(p) if c]))
        assert rho in entries
    return cols

t = symbols('t')
for m in (4, 6, 8):
    eta = (3*m, 2*m, m, 0)
    beta = (4, 2, 1, 0)
    lam = tuple(a+b for a, b in zip(eta, beta))
    mu = tuple(a+b for a, b in zip(eta, reversed(beta)))
    states = set()
    for a, b, c in product(range(5), range(6), range(5)):
        nu = (lam[0]-a, lam[1]+a-b, lam[2]+b-c, c)
        if nu == tuple(sorted(nu, reverse=True)):
            states.add(nu)
    order = sorted(states, reverse=True)
    assert (order[0], order[-1]) == (lam, mu)
    orbit = {tuple(a+b for a, b in zip(eta, p)) for p in permutations(beta)}
    assert len(orbit) == 24 and orbit <= states
    cols = hl_columns(states)
    rows = {}
    for nu in order:
        row = []
        for b, s in perms:
            alpha = tuple(x+y-z for x, y, z in zip(nu, delta, b))
            rho = tuple(sorted(alpha, reverse=True))
            if min(alpha) >= 0 and rho in states:
                assert b == delta or rho > nu
                row.append((rho, alpha, b, s))
        rows[nu] = row
    print("m, lambda, mu, interval size:", m, lam, mu, len(order), flush=True)

    for k in (2, 3, 5):
        N = k*m+1
        spectrum = lambda nu: sorted((k*x+y) % N for x, y in zip(nu, delta))
        assert all(spectrum(nu) == spectrum(lam) for nu in orbit)
        hooks = [k*(width-j)+1+sum(x >= j for x in lam[i+1:])
                 for i, width in enumerate(lam) for j in range(1, width+1)]
        F = one
        for h in hooks:
            F = np.convolve(F, np.ones(h, dtype=object))
        C = {lam: F}
        E = [k*x+y for x, y in zip(lam, delta)]
        # Clear the x-Vandermonde in D P = E_lambda P. At x^(nu+delta)
        # the identity permutation contributes (E_nu-E_lambda) C_nu.
        for nu in order[1:]:
            grouped = defaultdict(Counter)
            for rho, alpha, b, s in rows[nu]:
                if b != delta:
                    v = grouped[rho]
                    for x, y, e in zip(alpha, b, E):
                        v[k*x+y] += s
                        v[e] -= s
            rhs = lin((C[rho], e, c) for rho, v in grouped.items() for e, c in v.items())
            diff = Counter(E)
            diff.subtract(k*x+y for x, y in zip(nu, delta))
            C[nu] = exact(rhs, dense(diff))

        A = {}
        for nu in order:
            terms = [(C[rho], 0, s) for rho, alpha, b, s in rows[nu]]
            terms.extend((A[rho], e, -c) for rho, v in cols[nu] for e, c in v)
            A[nu] = lin(terms)

        p = A[mu]
        nz = [d for d, c in enumerate(p) if c]
        neg = [(d, p[d]) for d in nz if p[d] < 0]
        if not nz:
            print("k, zero polynomial:", k, flush=True)
            continue
        lo, hi = nz[0], nz[-1]
        mid = (lo+hi)//2
        phi = np.array([int(v) for v in reversed(Poly(cyclotomic_poly(N, t), t).all_coeffs())],
                       dtype=object)
        vA, w = 0, p
        while len(w) >= len(phi):
            q, r = divrem(w, phi)
            if any(r):
                break
            vA, w = vA+1, q
        print("k", k, "support", (lo, hi), "gaps", hi-lo+1-len(nz),
              "negative count", len(neg), "first negative", neg[:1],
              "endpoints", (p[lo], p[hi]), "middle", (mid, p[mid]),
              "Phi order (F,A)", (sum(h % N == 0 for h in hooks), vA),
              "coefficient-vector SHA256", sha256(','.join(map(str, p)).encode()).hexdigest(),
              flush=True)
```
