```python
from functools import cache
from collections import Counter
from math import comb, factorial, prod
import numpy as np

def partitions(n, cap):
    if n == 0:
        yield ()
    for h in range(1, min(n, cap) + 1):
        for rest in partitions(n - h, h):
            yield (h,) + rest

@cache
def character(lam, rho):
    if not rho:
        return int(not lam)
    r, l = rho[0], len(lam)
    beads = [a + l - 1 - i for i, a in enumerate(lam)]
    result = 0
    for b in beads:
        c = b - r
        if c < 0 or c in beads:
            continue
        moved = sorted([u for u in beads if u != b] + [c], reverse=True)
        nu = tuple(v for i, u in enumerate(moved) if (v := u - l + 1 + i))
        result += (-1)**sum(c < u < b for u in beads) * character(nu, rho[1:])
    return result

def cells(lam):
    return [(w - j - 1, 1 + sum(v > j for v in lam[i+1:]))
            for i, w in enumerate(lam) for j in range(w)]

def dominated(lam, mu):
    return all(sum(lam[:i]) <= sum(mu[:i])
               for i in range(1, max(len(lam), len(mu)) + 1))

def field_power(a, e, p):
    b = np.ones_like(a)
    while e:
        if e & 1:
            b = b * a % p
        a = a * a % p
        e >>= 1
    return b

def modular_numerators(n, parts, shapes, K, chi, z, p):
    # Evaluate a single polynomial Gram-Schmidt at t=q^K on an NTT coset.
    s = len(parts)
    bounds = [(sum(a for a, l in c), sum(l for a, l in c)) for c in shapes]
    L = 1 << max(A + K*B for A, B in bounds).bit_length()
    g = 3
    omega = pow(g, (p-1)//L, p)
    assert pow(omega, L, p) == 1 and pow(omega, L//2, p) != 1
    q = np.array([g * pow(omega, i, p) % p for i in range(L)], dtype=np.int64)
    Q = [np.ones_like(q)]
    for _ in range(max(n*K, max(a+K*l for c in shapes for a, l in c))):
        Q.append(Q[-1] * q % p)
    ratio = {}
    for r in range(1, n+1):
        den = (1 - Q[K*r]) % p
        assert np.all(den)
        ratio[r] = (1 - Q[r]) * field_power(den, p-2, p) % p
    weights = np.empty((s, L), dtype=np.int64)
    for i, rho in enumerate(parts):
        weights[i] = pow(int(z[i]), -1, p)
        for r in rho:
            weights[i] = weights[i] * ratio[r] % p
    cp = (chi[:, None, :] * chi[None, :, :]).reshape(s*s, s)
    assert int(np.abs(cp).sum(axis=1).max()) * p < 2**63
    G = ((cp @ weights) % p).reshape(s, s, L)
    T = np.zeros_like(G)
    for i in range(s):
        T[i, i] = 1
    for i in range(s):
        assert np.all(G[i, i])
        if i+1 < s:
            mult = G[i+1:, i] * field_power(G[i, i], p-2, p) % p
            G[i+1:, i+1:] -= mult[:, None, :] * G[i:i+1, i+1:] % p
            G[i+1:, i+1:] %= p
            T[i+1:, :i+1] -= mult[:, None, :] * T[i:i+1, :i+1] % p
            T[i+1:, :i+1] %= p

    bits = L.bit_length() - 1
    rev = [int(format(i, f"0{bits}b")[::-1], 2) for i in range(L)]
    stages = []
    for h in (1 << b for b in range(bits)):
        step = pow(omega, -(L//(2*h)), p)
        stages.append(np.array([pow(step, j, p) for j in range(h)], dtype=np.int64))
    scale = np.array([pow(L, -1, p) * pow(g, -j, p) % p for j in range(L)],
                     dtype=np.int64)

    rows = []
    for i, (A, B) in enumerate(bounds):
        H = np.ones_like(q)
        for a, l in shapes[i]:
            H = H * (1 - Q[a+K*l]) % p
        V = np.ascontiguousarray(np.take(T[i, :i+1] * H % p, rev, axis=-1))
        for tw in stages:
            h = len(tw)
            U = V.reshape(-1, L//(2*h), 2*h)
            left = U[:, :, :h].copy()
            right = U[:, :, h:] * tw % p
            U[:, :, :h] = (left + right) % p
            U[:, :, h:] = (left - right) % p
        V = V * scale % p
        idx = K*np.arange(B+1)[:, None] + np.arange(A+1)[None, :]
        unused = np.ones(L, dtype=bool)
        unused[idx] = False
        assert not np.any(V[:, unused])
        rows.append(V[:, idx])
    return rows

def check_shape(mu, targets, N, A, B, stats, examples):
    n, t = sum(mu), len(targets)
    N = N.astype(object)
    m = np.arange(B+1)
    fixed = np.empty((n, t, B+1, A), dtype=object)
    mixed = np.zeros((n, n, t, B+1), dtype=object)

    def tally(kind, v, label):
        pos = int(np.count_nonzero(v > 0))
        neg = int(np.count_nonzero(v < 0))
        stats[kind] += (pos, v.size - pos - neg, neg)
        if neg and len(examples[kind]) < 4:
            ix = tuple(map(int, np.argwhere(v < 0)[0]))
            examples[kind].append((mu, targets[ix[0]], label, ix[1:], int(v[ix])))

    for k in range(1, A+n+1):
        D = A + k*B - n
        W = max(A+k*B+1, (B+1)*k if k > A else 0)
        C = np.zeros((t, W), dtype=object)
        for j in range(B+1):
            C[:, k*j:k*j+A+1] += N[:, j, :]
        for _ in range(n):
            C = C.cumsum(axis=1)
        assert not np.any(C[:, D+1:])
        assert np.array_equal(C[:, :D+1], C[:, D::-1])
        if k == 1:
            for i, lam in enumerate(targets):
                if lam != mu:
                    assert not np.any(C[i])
        if k <= A:
            tally(0, C[:, :D+1], ("k", k))
        else:
            u = k-A-1
            if A:
                fixed[u] = C[:, (m*k)[:, None] + np.arange(A)]
            for x in range(u+1):
                mixed[x, u-x] = C[:, m*k+A+x]
            if np.any(C < 0) and len(examples[3]) < 4:
                i, d = map(int, np.argwhere(C < 0)[0])
                examples[3].append((mu, targets[i], k, d, int(C[i, d])))

    for b in range(n):
        tally(1, fixed[0], ("delta_y", b))
        if b+1 < n:
            fixed = np.diff(fixed, axis=0)
    for a in range(n):
        line = mixed[0, :n-a]
        for b in range(n-a):
            tally(2, line[0], ("delta_x_y", a, b))
            if b+1 < n-a:
                line = np.diff(line, axis=0)
        if a+1 < n:
            mixed = np.diff(mixed, axis=0)

primes = (998244353, 469762049)
p, h = primes
modulus = p*h
inv = pow(p, -1, h)
total = np.zeros((3, 3), dtype=np.int64)
coverage = np.zeros(3, dtype=np.int64)
examples = [[], [], [], []]
print("Counts: sources, dominated pairs, all pairs; then (positive, zero, negative)"
      " for direct coefficients, fixed-r differences, mixed differences.", flush=True)
for n in range(1, 10):
    parts = sorted(partitions(n, n))
    s = len(parts)
    K = 1 + comb(n, 2)
    shapes = list(map(cells, parts))
    chi = np.array([[character(lam, rho) for rho in parts] for lam in parts],
                   dtype=np.int64)
    z = np.array([prod(r**v * factorial(v) for r, v in Counter(rho).items())
                  for rho in parts], dtype=np.int64)
    assert np.array_equal((chi * (factorial(n)//z)) @ chi.T,
                          factorial(n)*np.eye(s, dtype=np.int64))
    # (2.5): per fixed monomial at most 2^n n! signed fillings.
    # Alternant extraction of a Schur coefficient uses at most another n! terms.
    bound = 2**n * factorial(n)**2
    assert 2*bound < modulus
    X, Y = [modular_numerators(n, parts, shapes, K, chi, z, prime)
            for prime in primes]
    stats = np.zeros_like(total)
    pairs = 0
    for i, mu in enumerate(parts):
        N = X[i] + p * (((Y[i] - X[i]) % h) * inv % h)
        N = np.where(N > modulus//2, N-modulus, N)
        assert np.max(np.abs(N)) <= bound
        assert np.array_equal(N, (-1)**n * N[:, ::-1, ::-1])
        B, A = N.shape[1]-1, N.shape[2]-1
        diag = np.zeros((B+1, A+1), dtype=np.int64)
        diag[0, 0] = 1
        for a, l in shapes[i]:
            diag[l:, a:] -= diag[:B+1-l, :A+1-a].copy()
        assert np.array_equal(N[i], diag)
        use = [j for j, lam in enumerate(parts) if dominated(lam, mu)]
        assert all(j <= i for j in use)
        assert all(not np.any(N[j]) for j in range(i+1) if j not in use)
        pairs += len(use)
        check_shape(mu, [parts[j] for j in use], N[use], A, B, stats, examples)
    coverage += (s, pairs, s*s)
    total += stats
    print(n, (s, pairs, s*s), stats.tolist(), flush=True)
print("TOTAL", coverage.tolist(), total.tolist())
print("Negative examples [direct, fixed Newton, mixed Newton, specialized tail]:", examples)
```
