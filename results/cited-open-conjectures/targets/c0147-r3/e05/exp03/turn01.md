```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod
import numpy as np

N = 32  # Work modulo q^32.
Z = np.zeros(N, dtype=object)
ONE = Z.copy()
ONE[0] = 1

def mul(a, b):
    return np.convolve(a, b)[:N]

def transpose(lam):
    return tuple(sum(x >= j for x in lam) for j in range(1, max(lam, default=0) + 1))

def leq(a, b):
    return all(sum(a[:i]) <= sum(b[:i]) for i in range(1, max(len(a), len(b)) + 1))

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

@cache
def strips(lam):
    ranges = [range(b, a+1) for a, b in zip(lam, lam[1:] + (0,))]
    return tuple((tuple(x for x in eta if x), sum(lam)-sum(eta))
                 for eta in product(*ranges))

@cache
def straighten(seq):
    L = len(seq)
    b = [v + L-1-i for i, v in enumerate(seq)]
    if len(set(b)) != L:
        return 0, ()
    inv = sum(b[i] < b[j] for i in range(L) for j in range(i+1, L))
    shape = tuple(v-(L-1-i) for i, v in enumerate(sorted(b, reverse=True)))
    return (-1)**inv, tuple(x for x in shape if x)

@cache
def hall_littlewood(content):
    # Schur coefficients K_{shape,content}(q) of Q'_content.
    # Prepend a by the creation operator sum_j q^j S_{a+j} h_j^perp.
    if not content:
        return {(): ONE}
    a, tail = content[0], content[1:]
    out = {}
    for shape, p in hall_littlewood(tail).items():
        for eta, j in strips(shape):
            sign, new = straighten((a+j,) + eta)
            if sign:
                if new not in out:
                    out[new] = Z.copy()
                out[new][j:] += sign * p[:N-j]
    return {shape: p for shape, p in out.items() if any(p)}

@cache
def W(mu):
    return {transpose(shape): p for shape, p in hall_littlewood(transpose(mu)).items()}

def first_correction(mu):
    exposed = Z.copy()
    lower = {}
    for i, (a, b) in enumerate(zip(mu, mu[1:] + (0,))):
        gap = a-b
        if not gap:
            continue
        exposed[:gap] += 1
        beta = list(mu)
        beta[i] -= 1
        beta = tuple(x for x in beta if x) + (0,)
        for j in range(i+1, len(beta)):
            h = beta[j-1] - beta[j]
            if not h:
                continue
            nu = list(beta)
            nu[j] += 1
            nu = tuple(x for x in nu if x)
            # [gap]_q from removing in row i; 1-q^h from adding in row j.
            weight = Z.copy()
            weight[:gap] += 1
            weight[h:h+gap] -= 1
            assert nu != mu and leq(nu, mu) and nu not in lower
            lower[nu] = weight
    V = {lam: mul(exposed, p) for lam, p in W(mu).items()}
    for nu, weight in lower.items():
        for lam, p in W(nu).items():
            if lam not in V:
                V[lam] = Z.copy()
            V[lam] += mul(weight, p)
    assert np.array_equal(W(mu)[mu], ONE) and np.array_equal(V[mu], exposed)
    return V

@cache
def rim_removals(lam, r):
    L = len(lam)
    beta = tuple(x + L-1-i for i, x in enumerate(lam))
    out = []
    for i, x in enumerate(beta):
        y = x-r
        if y < 0 or y in beta:
            continue
        new = sorted(beta[:i] + (y,) + beta[i+1:], reverse=True)
        shape = tuple(v-(L-1-j) for j, v in enumerate(new))
        out.append((tuple(v for v in shape if v), (-1)**sum(y < v < x for v in beta)))
    return tuple(out)

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    return sum(sign * chi(nu, rho[1:]) for nu, sign in rim_removals(lam, rho[0]))

def verify_from_definitions(mu, ps, V):
    # In addition to the monic and integral-form diagonals, verify the
    # q,t Gram orthogonality of W-tV modulo (q^32,t^2), using (2.1).
    n = sum(mu)
    assert all(leq(x, mu) for x in set(W(mu)) | set(V))
    chars = np.array([[chi(lam, rho) for rho in ps] for lam in ps], dtype=object)
    w = chars.T @ np.stack([W(mu).get(lam, Z) for lam in ps])
    v = chars.T @ np.stack([V.get(lam, Z) for lam in ps])
    for i, rho in enumerate(ps):
        u = w[i].copy()
        h = rho.count(1)*u - v[i]
        for r in rho:
            u[r:] -= u[:-r].copy()
            h[r:] -= h[:-r].copy()
        z = prod(r**m * factorial(m) for r, m in Counter(rho).items())
        w[i] = (factorial(n)//z)*u
        v[i] = (factorial(n)//z)*h
    rows = chars[[i for i, lam in enumerate(ps) if not leq(mu, lam)], :]
    assert not np.any(rows @ w), "constant-in-t Gram residual"
    assert not np.any(rows @ v), "linear-in-t Gram residual"

for mu in [(5,5,2,2), (6,5,2,2), (6,5,3,2)]:
    n = sum(mu)
    ps = list(partitions(n, n))
    targets = [lam for lam in ps if leq(lam, mu)]
    V = first_correction(mu)
    verify_from_definitions(mu, ps, V)
    den = np.array([comb(n+d-1, d) for d in range(N)], dtype=object)
    counts = Counter()
    zero_ks = set()
    closest = hit = None
    checkpoint_lam = mu[:-1] + (mu[-1]-1, 1)
    for lam in targets:
        aseq = mul(W(mu).get(lam, Z), den)
        bseq = mul(V.get(lam, Z), den)
        for k in range(2, 17):
            for j in range(k):
                d = k+j
                A, B = int(aseq[d]), int(bseq[j])
                C = A-B
                counts["positive" if C > 0 else "negative" if C < 0 else "zero"] += 1
                if C == 0:
                    zero_ks.add(k)
                    counts["zero_with_nonzero_correction"] += int(B != 0)
                if C < 0 and hit is None:
                    hit = (lam, k, d, A, B, C)
                if j and lam != mu and A > 0 and B > 0:
                    ratio = Fraction(B, A)
                    if closest is None or ratio > closest[0]:
                        closest = (ratio, lam, k, d, A, B, C)
                if lam == checkpoint_lam and k == 16 and d == 31:
                    checkpoint = (lam, k, d, A, B, C)
    assert sum(counts[x] for x in ("positive", "zero", "negative")) == 135*len(targets)
    print("mu", mu, "targets", len(targets), "Gram residuals zero through q^31")
    print("signs", {x: counts[x] for x in ("positive", "zero", "negative")},
          "zeros with nonzero correction", counts["zero_with_nonzero_correction"],
          "k having zeros", sorted(zero_ks))
    print("max B/A for strict lambda, d>k, A,B>0; ratio,lambda,k,d,A,B,C:", closest)
    print("checkpoint lambda,k,d,A,B,C:", checkpoint, "first negative:", hit, flush=True)
```
