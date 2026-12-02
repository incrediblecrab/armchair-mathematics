```python
from fractions import Fraction
from math import factorial, prod
import numpy as np

def band(A, h, p):
    B = A + h - 1
    rows = range(1, B // 2 + 1)
    lam = tuple(B - 2*i + 1 - int(p is not None and 1 < i < B//2 and i % 3 == p)
                for i in rows)
    mu = tuple(max(0, A - 2*i) + int(p is not None and 1 < i < A//2 and i % 3 == 0)
               for i in rows)
    for part in (lam, mu):
        assert all(a > b or a == b == 0 for a, b in zip(part, part[1:]))
    cells = [(i, j) for i in rows for j in range(i + mu[i-1], i + lam[i-1])]
    P = set(cells)
    expected = {(i, r-i) for r in range(A, B+1) for i in range(1, r//2+1)
                if not (p is not None and 1 < i < r//2 and
                        ((r == A and i % 3 == 0) or (r == B and i % 3 == p)))}
    assert P == expected
    for i, j in cells:
        assert i+j == A or (i-1, j) in P or (i, j-1) in P
        assert i+j == B or (i+1, j) in P or (i, j+1) in P
    return lam, mu, cells

def filling_counts(lam, mu, d, last):
    masks = []
    def visit(r, prev, mask, offset):
        if r == len(lam):
            masks.append(mask)
            return
        for v in range(mu[r], min(lam[r], max(0, prev-1)) + 1):
            prefix = ((1 << (v-mu[r])) - 1) << offset
            visit(r+1, v, mask | prefix, offset+lam[r]-mu[r])
    visit(0, lam[0]+1, 0, 0)
    idx = {s: i for i, s in enumerate(masks)}
    full = idx[(1 << d)-1]
    edges = []
    for c in range(d):
        bit = 1 << c
        src, dst = [], []
        for i, s in enumerate(masks):
            if s & bit and (j := idx.get(s ^ bit)) is not None:
                src.append(j)
                dst.append(i)
        edges.append((np.array(src, dtype=np.intp), np.array(dst, dtype=np.intp)))
    # Each inclusion I <= J has one path adding J\I in row-major order.
    w = np.ones(len(masks), dtype=object)
    counts = [1]
    for t in range(2, last+1):
        for src, dst in edges:
            w[dst] += w[src]
        counts.append(int(w[full]))
    assert counts[1] == len(masks)
    return counts

def mul(a, b):
    out = [0] * (len(a)+len(b)-1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            out[i+j] += v*w
    return out

def evaluate(a, t):
    v = 0
    for c in reversed(a):
        v = v*t+c
    return v

def recover(counts, d, h):
    n, eps = (d-h)//2+1, (d-h) % 2
    xs = [j*(j+h-1) for j in range(1, n+1)]
    dd = [Fraction(counts[j-1], prod(range(j, j+h)) * (2*j+h-1)**eps)
          for j in range(1, n+1)]
    for k in range(1, n):
        for i in range(n-1, k-1, -1):
            dd[i] = (dd[i]-dd[i-1]) / (xs[i]-xs[i-k])
    q = [dd[-1]]
    for i in range(n-2, -1, -1):
        q = mul(q, [-xs[i], h-1, 1])
        q[0] += dd[i]
    if eps:
        q = mul(q, [h-1, 2])
    f = q
    for i in range(h):
        f = mul(f, [i, 1])
    assert len(f) == d+1 and f[-1] > 0 and f[0] == 0
    assert f[1] == factorial(h-1)*q[0]
    assert all(evaluate(f, j) == y for j, y in enumerate(counts, 1))
    return q[0], f

all_cases = []
for A in (12, 14):
    for h in (5, 6):
        group = []
        for p in (None, 0, 1, 2):
            lam, mu, cells = band(A, h, p)
            d = len(cells)
            counts = filling_counts(lam, mu, d, (d-h)//2 + 2)
            q0, f = recover(counts, d, h)
            bad = [(k, str(v)) for k, v in enumerate(f) if v < 0]
            print(f"A={A} h={h} p={p} d={d} F(2)={counts[1]} Q(0)={q0} H={f[1]} "
                  f"positive_degrees={sum(v>0 for v in f)} negative={bad}", flush=True)
            case = (q0, A, h, -1 if p is None else p, lam, tuple(x for x in mu if x), counts)
            all_cases.append(case)
            if p is not None:
                group.append(case)
            if bad:
                print("HIT: lambda,mu,positive-node counts:", case[4:], flush=True)
        best = min(group)
        print("notched minimum:", A, h, "phase", best[3], "Q(0)", best[0],
              "phase order", [r[3] for r in sorted(group)], flush=True)
print("global notched minimum (Q0,A,h,p,lambda,mu,counts):",
      min(r for r in all_cases if r[3] != -1))
```
