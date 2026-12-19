```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial, lcm
import numpy as np

def contained(a, b):
    return len(a) <= len(b) and all(x <= y for x, y in zip(a, b))

def connected(mu, lam):
    spans = [(i, i + m, i + x - 1) for i, x in enumerate(lam)
             if (m := mu[i] if i < len(mu) else 0) < x]
    return all(j == i + 1 and max(a, c) <= min(b, d)
               for (i, a, b), (j, c, d) in zip(spans, spans[1:]))

def moments(b):
    n = 1 << b
    parts = [tuple(x for x in range(b, 0, -1) if m & (1 << (x-1)))
             for m in range(n)]
    ix = {p: i for i, p in enumerate(parts)}
    edges = defaultdict(list)
    for i, p in enumerate(parts):
        for row, x in enumerate(p + (0,)):
            if x < b and (row == 0 or p[row-1] > x+1):
                q = p[:row] + (x+1,) + p[row+1:]
                edges[row, row+x].append((i, ix[q]))
    moves = [np.array(edges[cell], dtype=np.intp).T
             for cell in sorted(edges, reverse=True)]
    A = np.zeros((n, n), dtype=object)
    for i, p in enumerate(parts):
        A[i, ix[p[1:]]] = 1
    pairs = [(mu, tau) for tau in parts if tau and tau[0] == b
             for mu in parts if contained(mu, (b+1,) + tau)]
    ii = np.array([ix[mu] for mu, tau in pairs])
    jj = np.array([ix[tau] for mu, tau in pairs])
    layers = []
    limit = b + b*(b+1)//2
    for r in range(limit+2):
        if not A.any():
            break
        assert r <= limit
        layers.append(A[ii, jj])
        B = A.copy()
        # Remove cells in reverse linear-extension order for left Z;
        # undo forward insertion in reverse order for right Z^{-1}.
        for lo, hi in moves:
            B[lo, :] += B[hi, :]
        for lo, hi in moves:
            B[:, hi] -= B[:, lo]
        A = A - B
    return pairs, layers

# Independent DP: list actual strict partitions in [bottom,lam], then count
# strict chains by summing over every possible first proper inclusion.
def direct(lam, bottom=()):
    def gen(p):
        i = len(p)
        if i == len(lam):
            yield p
            return
        low = bottom[i] if i < len(bottom) else 0
        high = min(lam[i], p[-1]-1) if p else lam[i]
        if low == 0:
            yield p
        for x in range(max(low, 1), high+1):
            yield from gen(p+(x,))
    states = list(gen(()))
    above = [[j for j, q in enumerate(states) if p != q and contained(p, q)]
             for p in states]
    v = [int(p == lam) for p in states]
    out = [[] for _ in states]
    for k in range(1, sum(lam)-sum(bottom)+1):
        v = [sum(v[j] for j in js) for js in above]
        for a, x in zip(out, v):
            a.append(x)
    return dict(zip(states, out))

def chain_H(c):
    return sum((Fraction(x if k % 2 else -x, k)
                for k, x in enumerate(c, 1) if x), Fraction())

def beta(r, L):
    return Fraction(1, (L+r+1)*comb(L+r, r))

checks = 0
for b in range(1, 5):
    pairs, layers = moments(b)
    for L in (0, 1, 3):
        w = [beta(r, L) for r in range(len(layers))]
        last = None
        for (mu, tau), a in zip(pairs, zip(*layers)):
            if tau != last:
                lam = (b+1+L,) + tau
                counts = direct(lam)
                last = tau
            h = sum(v*x for v, x in zip(a, w) if v)
            ref = chain_H(counts[mu])
            assert h == ref, (mu, lam, L, a, h, ref)
            checks += 1
            if (b, L, tau, mu) == (3, 3, (3, 2, 1), (2, 1)):
                print("small example:", lam, mu, "H =", h,
                      "C =", counts[mu][:sum(lam)-sum(mu)])
print("independent small-core comparisons passed:", checks, flush=True)

b = 9
pairs, layers = moments(b)
print("boundary 9: admissible pairs =", len(pairs),
      "last nonzero matrix index =", len(layers)-1, flush=True)
fac = [factorial(r) for r in range(len(layers))]
D0 = lcm(*range(1, len(layers)+1))
sign0 = [D0//(r+1) for r in range(len(layers))]
stats, firsts = Counter(), Counter()
minimum = None
slowest_example = None
hit = None

def times_linear(p, c, extra=0):
    return ([p[0]*c+extra] +
            [p[j-1]+c*p[j] for j in range(1, len(p))] + [p[-1]])

def exact_integer_test(p):
    import sympy as sp
    X = sp.Symbol("L")
    P = sp.Poly.from_list(p[::-1], gens=X, domain=sp.ZZ)
    roots = P.intervals(inf=0, eps=sp.Rational(1, 4))
    # Every integer inside an isolator, and a representative integer in
    # every complementary interval that contains an integer.
    probes = {0, 1}
    for (a, z), mult in roots:
        for endpoint in (a, z):
            k = int(sp.floor(endpoint))
            probes.update(j for j in range(k-1, k+3) if j >= 0)
    return roots, next((j for j in sorted(probes) if P.eval(j) < 0), None)

for (mu, tau), a in zip(pairs, zip(*layers)):
    lam = (10,) + tau
    if not connected(mu, lam):
        stats["disconnected"] += 1
        assert not any(a), ("nonzero disconnected moment", mu, lam, a)
        continue
    stats["connected"] += 1
    nz = [r for r, v in enumerate(a) if v]
    if not nz:
        stats["identically zero connected"] += 1
        continue
    f, e = nz[0], nz[-1]
    firsts[f] += 1
    stats["negative first moment"] += int(a[f] < 0)
    stats["some negative moment"] += int(any(a[r] < 0 for r in nz))
    h0 = sum(a[r]*sign0[r] for r in nz)
    if minimum is None or h0 < minimum[0]:
        minimum = (h0, lam, mu, f, a[f])
    if slowest_example is None or f > slowest_example[0]:
        slowest_example = (f, lam, mu, a[f], e)
    # P = H times (L+1)...(L+e+1), in ascending monomial order.
    p = [a[f]*fac[f]]
    for r in range(f+1, e+1):
        p = times_linear(p, r+1, fac[r]*a[r])
    assert p[0]*D0 == h0*factorial(e+1)
    if min(p) < 0:
        stats["mixed or negative before padding"] += 1
        M = sum(lam)-sum(mu)
        assert e+1 <= M
        for c in range(e+2, M+1):
            p = times_linear(p, c)
            if min(p) >= 0:
                break
    if min(p) >= 0:
        # Descartes gives exactly zero positive real roots.
        stats["Descartes excludes positive roots"] += 1
        stats["strictly positive constant"] += int(p[0] > 0)
        continue
    stats["needed root isolation"] += 1
    roots, L = exact_integer_test(p)
    stats["nonnegative real roots isolated"] += len(roots)
    if L is not None:
        hit = (mu, tau, L, a)
        break

print("statistics:", dict(stats))
print("first nonzero moment index histogram:", sorted(firsts.items()))
print("largest first index example (r, core, mu, A_r, last r):", slowest_example)
if minimum:
    v, lam, mu, f, lead = minimum
    print("minimum H(0):", Fraction(v, D0), "core:", lam, "mu:", mu,
          "first r:", f, "A_r:", lead)
if hit:
    mu, tau, L, a = hit
    lam = (10+L,) + tau
    d = sum(lam)-sum(mu)
    C = direct(lam, mu)[mu]
    D = lcm(*range(1, d+1))
    S = sum((1 if k % 2 else -1)*(D//k)*v for k, v in enumerate(C, 1))
    assert S < 0 and Fraction(S, D) == sum(x*beta(r,L) for r,x in enumerate(a) if x)
    print("CERTIFIED HIT: lambda =", lam, "mu =", mu, "L =", L,
          "C =", C, "D =", D, "D*H =", S)
else:
    print("No negative integer-L moment in the complete boundary-9 sweep.")
```
