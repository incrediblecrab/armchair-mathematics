```python
import gzip
import json
import math
import tempfile
import time
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path

import numpy as np

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="hl15-", dir="."))
print("Numerator directory:", out, flush=True)

n, U, D = 15, 7, 105
BITS = 160
BASE = 1 << BITS
MASK = BASE - 1
HALF = BASE >> 1
focus = (6, 4, 3, 2)
control = (5, 5, 5)

@cache
def parts(s, cap):
    if s == 0:
        return ((),)
    return tuple((a,) + p for a in range(min(s, cap), 0, -1)
                 for p in parts(s-a, a))

@cache
def strips(mu):
    # Q_{mu/nu}(x;t) = x^{|mu|-|nu|} prod_{strip ends c}(1-t^{m_c(mu)}).
    mult = Counter(mu)
    col = [sum(a >= c for a in mu) for c in range(1, mu[0]+1)]
    ans = []
    for z in product(*(range(b, a+1) for a, b in zip(mu, mu[1:]+(0,)))):
        nu = tuple(a for a in z if a)
        if nu == mu:
            continue
        diff = [h-sum(a >= c for a in nu) for c, h in enumerate(col, 1)] + [0]
        ends = tuple(mult[c] for c in range(1, len(diff))
                     if diff[c-1] and not diff[c])
        ans.append((nu, sum(nu), ends))
    return ans

def phi(v, ends):
    for m in ends:
        v = v - (v << (BITS*m))
    return v

def zeros():
    return np.zeros((U+1, D+1), dtype=object)

def qfactor(v, a, b, inverse=False):
    # In-place factor (1-q^a t^b) or its reciprocal modulo q^{len(v)}.
    if not a:
        assert b and not inverse
        v -= v << (BITS*b)
        return
    while a < len(v):
        term = v[:-a] << (BITS*b) if b else v[:-a].copy()
        if not inverse:
            v[a:] -= term
            return
        v[a:] += term
        a, b = 2*a, 2*b

def unpack(v, tcap):
    # t=2^160 is an exact signed Kronecker encoding for the final numerator.
    # A coefficient is bounded by p(15)*2^15*(15!)^3 < 2^159:
    # superfillings of fixed content, Schur alternant, and Kostka tableaux.
    rows = []
    for v0 in v:
        z = int(v0)
        row = []
        while z:
            a = z & MASK
            if a >= HALF:
                a -= BASE
            row.append(a)
            z = (z-a) >> BITS
        assert len(row) <= tcap+1, (len(row), tcap)
        rows.append(row)
    while rows and not rows[-1]:
        rows.pop()
    return rows

def extract(mu, series):
    residual = series.copy()
    result = []
    nmu = sum(i*a for i, a in enumerate(mu))
    for i in range(U+1):
        m = n-2*i
        E = residual[i]  # A_{(15-i,i),mu}/c'_{(15-i,i)}
        for j in range(i+1, U+1):
            r = j-i
            w = E.copy()
            # [u^{i+r}]P_{(15-i,i)}(1,u) from the one-row Cauchy kernel.
            for h in range(r):
                qfactor(w, m-r+1+h, 0)
                qfactor(w, h, 1)
                qfactor(w, h+1, 0, True)
                qfactor(w, m-r+h, 1, True)
            residual[j] -= w
        lam = (n-i, i)
        N = sum(a*(a-1)//2 for a in lam)
        w = E[:N+1].copy()
        for row, a in enumerate(lam):
            for c in range(1, a+1):
                qfactor(w, a-c+1, int(row == 0 and c <= i))
        A = unpack(w, n+i+nmu)
        assert bool(A) == (mu[0] <= n-i)
        if A:
            assert len(A) == N+1
        result.append(A)
    return result

def at_k(A, k):
    terms = [(k*i+j, a) for i, row in enumerate(A)
             for j, a in enumerate(row) if a]
    v = [0]*(1+max(d for d, a in terms))
    for d, a in terms:
        v[d] += a
    for _ in range(n):
        for d in range(1, len(v)):
            v[d] += v[d-1]
        assert v.pop() == 0
    while v and not v[-1]:
        v.pop()
    return v

def process(targets):
    need = {()}
    def visit(mu):
        if mu not in need:
            need.add(mu)
            for nu, _, _ in strips(mu):
                visit(nu)
    for mu in targets:
        visit(mu)
    uses = Counter(nu for mu in need if mu for nu, _, _ in strips(mu))
    one = zeros()
    one[0, 0] = 1
    memo = {(): (one, one)}
    for mu in sorted(need-{()}, key=lambda p: (sum(p), p)):
        s = sum(mu)
        V, W = zeros(), zeros()
        for nu, m, ends in strips(mu):
            T, H = memo[nu]
            e = s-m
            V[:, m:] += phi(T[:, :D+1-m], ends)
            if e <= U:
                W[e:] += phi(H[:-e], ends)
            uses[nu] -= 1
            if uses[nu] == 0:
                del memo[nu]
        # Alphabet A=(1+u)/(1-q), H=qA+1, A=H+u.
        # T=Q_mu[A], and (1-q^s)T=V+W by branching twice.
        T = V+W
        h = s
        while h <= D:
            T[:, h:] += T[:, :-h].copy()
            h *= 2
        if s < n:
            memo[mu] = (T, T-W)
            continue
        block = extract(mu, T)
        with gzip.open(out/("-".join(map(str, mu))+".json.gz"), "wt") as f:
            json.dump(block, f, separators=(",", ":"))
        if mu in (focus, control):
            A = block[5]
            lo = next(i for i, row in enumerate(A) if row)
            print("lambda=(10,5), mu=", mu, "bidegree=",
                  (len(A)-1, max(map(len, A))-1), "lowest q row=", (lo, A[lo]),
                  "raw negative terms=", sum(a < 0 for row in A for a in row),
                  flush=True)
            for k in (1, 2, 7, 30):
                v = at_k(A, k)
                low = next(d for d, a in enumerate(v) if a)
                print(" k, support endpoints, first four, last, negatives, holes:",
                      k, (low, len(v)-1), v[low:low+4], v[-1],
                      sum(a < 0 for a in v), v[low:].count(0), flush=True)
                if mu == control and k == 30:
                    assert v[1605] == 7649649455461
            if mu == control:
                assert lo == 5 and A[5] == [1, -1, -1, 0, 1, 1, -1]

assert len(parts(n, n)) == 176
assert 176 * 2**15 * math.factorial(15)**3 < HALF
process((focus, control))
for lead in range(1, n+1):
    targets = [p for p in parts(n, n) if p[0] == lead and p not in (focus, control)]
    if targets:
        process(targets)
    print("first part", lead, "complete; files", len(list(out.glob("*.json.gz"))),
          "elapsed", round(time.monotonic()-start, 1), flush=True)
assert len(list(out.glob("*.json.gz"))) == 176
```
