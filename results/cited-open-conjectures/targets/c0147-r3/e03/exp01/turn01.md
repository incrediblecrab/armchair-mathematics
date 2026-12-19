```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial, prod
import numpy as np
from sympy import nextprime, primitive_root

n = 9

def partitions(s, cap):
    if s == 0:
        yield ()
    for h in range(min(s, cap), 0, -1):
        for tail in partitions(s-h, h):
            yield (h,) + tail

parts = sorted(partitions(n, n))  # Increasing lex order extends dominance.
N = len(parts)
assert N == 30

def dominates(mu, la):
    return all(sum(mu[:i]) >= sum(la[:i]) for i in range(1, n+1))

@cache
def character(la, rho):
    if not rho:
        return int(not la)
    L = len(la)
    beta = [h+L-1-i for i, h in enumerate(la)]
    ans = 0
    for j, b in enumerate(beta):
        w = b-rho[0]
        if w < 0 or w in beta:
            continue
        moved = sorted(beta[:j]+[w]+beta[j+1:], reverse=True)
        nu = tuple(v-L+1+i for i, v in enumerate(moved) if v > L-1-i)
        sign = (-1)**sum(w < x < b for x in beta)
        ans += sign*character(nu, rho[1:])
    return ans

X = np.array([[character(la, rho) for rho in parts] for la in parts], dtype=np.int64)
z = [prod(r**m * factorial(m) for r, m in Counter(rho).items()) for rho in parts]
assert np.array_equal((X*(factorial(n)//np.array(z))) @ X.T,
                      factorial(n)*np.eye(N, dtype=np.int64))
xx = (X[:, None, :]*X[None, :, :]).reshape(N*N, N)
cells = [[(h-j-1, 1+sum(v > j for v in mu[i+1:]))
          for i, h in enumerate(mu) for j in range(h)] for mu in parts]
bounds = [(sum(a for a, l in c), sum(l for a, l in c)) for c in cells]
nq = 1+max(a for a, t in bounds)
nt = 1+max(t for a, t in bounds)

def vandermonde_inverse(xs, p):
    m = len(xs)
    v = np.array([[pow(x, j, p) for j in range(m)] for x in xs], dtype=np.int64)
    r = np.concatenate((v, np.eye(m, dtype=np.int64)), axis=1)
    for j in range(m):
        h = next(i for i in range(j, m) if r[i, j])
        if h != j:
            r[[j, h]] = r[[h, j]]
        r[j] = r[j]*pow(int(r[j, j]), -1, p) % p
        f = r[:, j].copy()
        f[j] = 0
        r = (r-f[:, None]*r[j]) % p
    assert np.array_equal(v @ r[:, m:] % p, np.eye(m, dtype=np.int64))
    return r[:, m:]

def interpolate_gram(p):
    g = int(primitive_root(p))
    qs = [pow(g, j+1, p) for j in range(nq)]
    ts = [pow(g, j+1, p) for j in range(nt)]
    qi, ti = vandermonde_inverse(qs, p), vandermonde_inverse(ts, p)
    tp = np.array([[pow(t, h, p) for t in ts] for h in range(n+1)], dtype=np.int64)
    den = {h: np.array([pow(1-int(v), -1, p) for v in tp[h]], dtype=np.int64)
           for h in range(1, n+1)}
    iz = [pow(v, -1, p) for v in z]
    values = np.empty((nq, nt, N, N), dtype=np.int64)
    for iq, q in enumerate(qs):
        qp = [pow(q, h, p) for h in range(n+1)]
        w = np.empty((N, nt), dtype=np.int64)
        for j, rho in enumerate(parts):
            w[j] = iz[j]
            for h in rho:
                w[j] = w[j]*((1-qp[h])*den[h] % p) % p
        gram = ((xx @ w) % p).reshape(N, N, nt)
        P = np.broadcast_to(np.eye(N, dtype=np.int64)[:, :, None], gram.shape).copy()
        for c in range(N-1):
            invpivot = np.array([pow(int(v), -1, p) for v in gram[c, c]], dtype=np.int64)
            f = gram[c+1:, c]*invpivot % p
            gram[c+1:, c+1:] = (gram[c+1:, c+1:]-f[:, None, :]*gram[c, c+1:]) % p
            P[c+1:, :c+1] = (P[c+1:, :c+1]-f[:, None, :]*P[c, :c+1]) % p
        for m, cs in enumerate(cells):
            scale = np.ones(nt, dtype=np.int64)
            for a, l in cs:
                scale = scale*((1-qp[a]*tp[l]) % p) % p
            values[iq, :, m, :] = (P[m]*scale % p).T
    out = []
    for m, (A, T) in enumerate(bounds):
        v = (qi @ values[:, :, m, :].reshape(nq, nt*N) % p).reshape(nq, nt, N)
        b = (v.transpose(0, 2, 1) @ ti.T % p).transpose(1, 0, 2)
        assert not b[:, A+1:, :].any() and not b[:, :, T+1:].any()
        out.append(b[:, :A+1, :T+1].copy())
    return out

# (2.5) bounds any fixed monomial/bidegree coefficient by 2^n n!.
# Schur extraction by the n-variable alternant costs at most another n!.
height = 2**n * factorial(n)**2
p, p2 = int(nextprime(16_000_000)), int(nextprime(17_000_000))
M = p*p2
assert M > 2*height and 2*max(nq, nt, N)*p2**2 < 2**63
b1, b2 = interpolate_gram(p), interpolate_gram(p2)
ip = pow(p, -1, p2)
B = []
for m, (x, y) in enumerate(zip(b1, b2)):
    b = x+p*((y-x)*ip % p2)
    b = np.where(b > M//2, b-M, b)
    assert np.max(np.abs(b)) <= height
    assert np.array_equal(b, -b[:, ::-1, ::-1])
    diag = np.zeros_like(b[m])
    diag[0, 0] = 1
    for a, l in cells[m]:
        diag[a:, l:] -= diag[:diag.shape[0]-a, :diag.shape[1]-l].copy()
    assert np.array_equal(diag, b[m])
    assert all(not b[h].any() for h, la in enumerate(parts) if not dominates(parts[m], la))
    B.append(b)
print("exact reconstruction:", N, "shapes; grid", (nq, nt), "primes", (p, p2),
      "height bound", height, "max |b_ai|", max(int(np.abs(b).max()) for b in B), flush=True)

def differences(values):
    while values:
        yield values[0]
        values = [y-x for x, y in zip(values, values[1:])]

total = Counter()
unresolved, actual_hits = [], []
priorities = [(4, 3, 1, 1), (4, 3, 2)]
for mu in priorities + [mu for mu in parts if mu not in priorities]:
    m = parts.index(mu)
    A, T = bounds[m]
    stats = Counter()
    for h, la in enumerate(parts):
        if not dominates(mu, la):
            stats["triangular_zero_pairs"] += 1
            continue
        stats["dominated_pairs"] += 1
        b = B[m][h]
        terms = [(int(a), int(i), int(b[a, i])) for a, i in zip(*np.nonzero(b))]
        Q = {}
        for k in range(1, A+11):
            D = A+k*T
            v = [0]*(D+1)
            for a, i, c in terms:
                v[a+k*i] += c
            for _ in range(n):
                v = list(accumulate(v))
            assert not any(v[D-n+1:])
            v = v[:D-n+1]
            assert v == v[::-1]
            Q[k] = v
            if k <= A:
                stats["small_coefficients"] += len(v)
                stats["small_zero"] += v.count(0)
            for d, c in enumerate(v):
                if c < 0:
                    stats["sample_negative"] += 1
                    if len(actual_hits) < 12:
                        actual_hits.append((mu, la, k, d, c))

        def at(k, d):
            return Q[k][d] if d < len(Q[k]) else 0

        def record(kind, tag, dif, sample_min):
            stats[kind+"_windows"] += 1
            stats[kind+"_negative_diffs"] += sum(x < 0 for x in dif)
            stats[kind+"_positive_diffs"] += sum(x > 0 for x in dif)
            stats[kind+"_zero_diffs"] += dif.count(0)
            if min(dif) < 0:
                stats[kind+"_uncertified"] += 1
                if len(unresolved) < 40:
                    unresolved.append((mu, la, kind, tag, min(dif), sample_min))
            elif not any(dif):
                stats[kind+"_identically_zero"] += 1

        for j in range(T+1):
            for r in range(A+1):
                vals = [at(k, j*k+r) for k in range(A+1, A+10)]
                record("start", (j, r), list(differences(vals)), min(vals))
            rows = [[at(A+2+u+v, j*(A+2+u+v)+A+1+v) for v in range(9-u)]
                    for u in range(9)]
            mn = min(map(min, rows))
            dif = []
            while rows:
                dif.extend(differences(rows[0]))
                rows = [[y-x for x, y in zip(lo, hi)] for lo, hi in zip(rows, rows[1:])]
            assert len(dif) == 45
            record("gap", j, dif, mn)
            if mu in priorities and la == (3, 2, 2, 1, 1) and j == 3:
                k = A+2
                print("gap example (mu,lambda,k,d,coefficient):",
                      mu, la, k, j*k+A+1, dif[0], flush=True)
    total.update(stats)
    print(mu, "A,T", (A, T), "dominated", stats["dominated_pairs"],
          "small coefficients", stats["small_coefficients"],
          "start/gap windows", (stats["start_windows"], stats["gap_windows"]),
          "uncertified", stats["start_uncertified"]+stats["gap_uncertified"], flush=True)
print("TOTAL", dict(sorted(total.items())))
print("UNCERTIFIED examples (mu,lambda,kind,window,min difference,min sampled coefficient):", unresolved)
print("ACTUAL NEGATIVE candidates (mu,lambda,k,d,coefficient):", actual_hits)
```
