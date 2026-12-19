```python
from functools import cache
from itertools import accumulate
from math import comb, factorial
from collections import Counter
import numpy as np

mu = (6, 5, 4, 3, 2, 1)
n, A, L = sum(mu), 35, 20
fac = factorial(n)

def parts(n, cap):
    if not n:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for v in parts(n-a, a):
            yield (a,) + v

rho = list(parts(n, n))
targets = [v for v in rho if all(x <= y for x, y in
                                  zip(accumulate(v), accumulate(mu)))]
assert len(targets) == 288 and targets[0] == mu

@cache
def hooks(v, p):
    h = len(v)
    beta = tuple(x+h-1-i for i, x in enumerate(v))
    out = []
    for i, b in enumerate(beta):
        c = b-p
        if c < 0 or c in beta:
            continue
        moved = sorted(beta[:i]+beta[i+1:]+(c,), reverse=True)
        w = tuple(x-h+1+j for j, x in enumerate(moved) if x-h+1+j)
        out.append((w, (-1)**sum(c < x < b for x in beta)))
    return out

@cache
def character(v, cycle):
    if not cycle:
        return int(not v)
    return sum(sign*character(w, cycle[1:])
               for w, sign in hooks(v, cycle[0]))

chi = np.array([[character(v, p) for p in rho] for v in targets], dtype=object)
character.cache_clear()

def z(p):
    ans = 1
    for a, m in Counter(p).items():
        ans *= a**m * factorial(m)
    return ans

scale = np.array([fac//z(p) for p in rho], dtype=object)

def lower_correction(residual, leading):
    num = chi @ (scale*residual)
    assert all(x % fac == 0 for x in num)
    ans = -(num//fac)
    ans[0] = leading
    return ans

def numerator_weight(p, limit):
    v = [1]+[0]*limit
    for a in p:
        for i in range(limit, a-1, -1):
            v[i] -= v[i-a]
    return v

W = np.array([numerator_weight(p, n) for p in rho], dtype=object).T
B1 = np.array([p.count(1) for p in rho], dtype=object)
B2 = np.array([comb(p.count(1)+1, 2)+p.count(2) for p in rho], dtype=object)
Y = np.zeros((3, A+1, len(rho)), dtype=object)
Z = np.zeros_like(Y)
X = np.zeros((3, A+1, len(targets)), dtype=object)
# Schur-coordinate solve: the (0,0) Gram coefficient is the identity.
# Z is the power-sum character transform multiplied by prod(1-q^part).
lead = {(0, 0): 1, (1, 0): -6, (2, 0): 15, (2, 1): -5}
for j in range(3):
    for d in range(A+1):
        tail = np.zeros(len(rho), dtype=object)
        for e in range(1, min(n, d)+1):
            tail += W[e]*Y[j, d-e]
        residual = tail.copy()
        if j >= 1:
            residual += B1*Z[j-1, d]
        if j == 2:
            residual += B2*Z[0, d]
        X[j, d] = lower_correction(residual, lead.get((j, d), 0))
        Y[j, d] = chi.T @ X[j, d]
        Z[j, d] = tail+Y[j, d]

print("Numerator layers (nonzeros, min, max):",
      [(np.count_nonzero(v), v.min(), v.max()) for v in X], flush=True)

def direct(k, D):
    # Independent specialization BEFORE constructing any Gram coefficient.
    ww = []
    for p in rho:
        v = numerator_weight(p, D)
        for a in p:
            b = k*a
            for i in range(b, D+1):
                v[i] += v[i-b]
        ww.append(v)
    ww = np.array(ww, dtype=object).T
    top = [1]+[0]*D
    for a in range(6):
        b = a+k*(a+1)
        for _ in range(6-a):
            for d in range(D, b-1, -1):
                top[d] -= top[d-b]
    out, prev = [], []
    for d in range(D+1):
        residual = np.zeros(len(rho), dtype=object)
        for e in range(1, d+1):
            residual += ww[e]*prev[d-e]
        x = lower_correction(residual, top[d])
        prev.append(chi.T @ x)
        out.append(x)
    for _ in range(n):
        for d in range(1, D+1):
            out[d] = out[d]+out[d-1]
    return out

cross = {k: direct(k, 3*k-1) for k in (1, 2, 3)}
counts = {key: [0, 0, 0] for key in ("square", "strip", "quadrant")}
mins = {}
def record(key, value, where):
    counts[key][0 if value < 0 else 1 if value == 0 else 2] += 1
    if key not in mins or value < mins[key][0]:
        mins[key] = (value, where)

def diff(v):
    return [y-x for x, y in zip(v, v[1:])]

first_negative = None
def check_actual(i, r, s, c):
    global first_negative
    if c < 0 and first_negative is None:
        first_negative = (i, r, s, c)

maxu = 3*(A+L)+2*(A+L)+2
h35 = None
cancel = (0, 1, None)
zero_cancel = (0, None)
for i, lam in enumerate(targets):
    g = []
    for j in range(3):
        v = X[j, :, i].tolist()+[0]*(maxu-A)
        for _ in range(n):
            v = list(accumulate(v))
        g.append(v)
    hv = g[0][71]+g[1][35]
    h35 = hv if h35 is None else min(h35, hv)
    def layers(r, s):
        return g[2][r], g[1][2*r+s+1], g[0][3*r+2*s+2]
    def actual(r, s):
        c = sum(layers(r, s))
        check_actual(i, r, s, c)
        return c
    for r in range(A):
        for s in range(A):
            k = r+s+1
            terms = layers(r, s)
            c = sum(terms)
            check_actual(i, r, s, c)
            if k in cross:
                assert c == cross[k][2*k+r][i]
            record("square", c, (lam, r, s))
            mass = -sum(x for x in terms if x < 0)
            if c > 0 and mass*cancel[1] > cancel[0]*c:
                cancel = (mass, c, (lam, k, 2*k+r, terms))
            if c == 0 and mass > zero_cancel[0]:
                zero_cancel = (mass, (lam, k, 2*k+r, terms))
        v = [actual(r, A+s) for s in range(L+1)]
        for b in range(L+1):
            record("strip", v[0], (lam, r, A, b))
            v = diff(v)
    rows = [[actual(A+a, b) for b in range(L+1-a)] for a in range(L+1)]
    for a in range(L+1):
        v = rows[0]
        for b in range(L+1-a):
            record("quadrant", v[0], (lam, A, 0, a, b))
            v = diff(v)
        rows = [[y-x for x, y in zip(u, v)] for u, v in zip(rows, rows[1:])]

print("Independent band-one checksum min H(35):", h35)
print("Counts [negative, zero, positive]:", counts)
print("Minima (strip and quadrant include order zero):", mins)
print("Largest negative-mass/positive-result cancellation:", cancel)
print("Largest negative mass in exact square zero:", zero_cancel)
print("Direct-specialization agreement for all targets at k=1,2,3")
if first_negative is not None:
    i, r, s, c = first_negative
    k = r+s+1
    d = 2*k+r
    independent = direct(k, d)[d][i]
    assert independent == c < 0
    print("Confirmed counterexample (mu, lambda, k, d, C):",
          mu, targets[i], k, d, independent)
else:
    print("No negative actual coefficient at the evaluated nodes.")
```
