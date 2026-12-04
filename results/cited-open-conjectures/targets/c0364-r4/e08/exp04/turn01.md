```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
from time import monotonic

N = 8
def pad(p):
    return tuple(p) + (0,) * (N - len(p))

def scale(p, m):
    return tuple(m*x for x in p)

def add3(a, b, c):
    return tuple(x+y+z for x, y, z in zip(a, b, c))

@lru_cache(maxsize=40000)
def strips(p, k):
    # q/p horizontal iff p[i] <= q[i] <= p[i-1] (no upper bound in row 0).
    caps = (k,) + tuple(p[i-1]-p[i] for i in range(1, N))
    q, out = list(p), []
    def visit(i, left):
        if not left:
            out.append(tuple(q))
        elif i < N:
            for x in range(min(left, caps[i])+1):
                q[i] = p[i]+x
                visit(i+1, left-x)
            q[i] = p[i]
    visit(0, k)
    return tuple(out)

def lattice(a, b, c):
    # All letters j+1 in a row are read before any letters j in that row.
    balance = 0
    for x, y, z in zip(a, b, c):
        balance -= z-y
        if balance < 0:
            return False
        balance += y-x
    return True

def product(A, B):
    out = Counter()
    for x in strips(A, B[0]):
        for y in strips(x, B[1]):
            if lattice(A, x, y):
                for r in strips(y, B[2]):
                    if lattice(x, y, r):
                        out[r] += 1
    return out

def lr(A, B, R):
    # Fixed output. Enumerate LR skew tableaux by the three letter counts in each row.
    if sum(A)+sum(B) != sum(R) or any(a > r for a, r in zip(A, R)):
        return 0
    @lru_cache(None)
    def row(i, u, v, p, q, s):
        if i == N:
            return int((p, q, s) == B[:3])
        d = R[i]-A[i]
        gap = A[i-1]-A[i] if i else R[0]
        if d > gap+u+v:
            return 0
        total = 0
        for z in range(max(0, d-gap-u), min(d, q-s, B[2]-s)+1):
            lo = max(0, d-z-gap, d-z-(B[0]-p))
            hi = min(d-z, p-q, B[1]-q)
            for y in range(lo, hi+1):
                x = d-y-z
                total += row(i+1, x, y, p+x, q+y, s+z)
        return total
    return row(0, 0, 0, 0, 0, 0)

def hook(r, t, m):
    # Count intermediate s by |t|-|s|. Jacobi-Trudi gives coeff[m]-coeff[m-1].
    if sum(t)-sum(r) != 3*m:
        return 0
    f = [1]+[0]*m
    for i in range(N):
        lo = max(0, t[i]-(r[i-1] if i else t[0]))
        hi = t[i]-max(r[i], t[i+1] if i+1 < N else 0)
        if hi < lo:
            return 0
        f = [sum(f[j-k] for k in range(lo, min(j, hi)+1)) for j in range(m+1)]
    return f[m]-f[m-1]

@lru_cache(maxsize=30000)
def tails(r, kind):
    if kind == "cells":
        return tuple((t, r+e, 1) for e in strips(r, 1) for t in strips(e, 1))
    w = Counter(t for s in strips(r, 2) for t in strips(s, 1))
    w.subtract(strips(r, 3))
    assert min(w.values()) >= 0
    return tuple((t, r, k) for t, k in w.items() if k)

def noncollinear(a, b, c):
    u = tuple(y-x for x, y in zip(a, b))
    v = tuple(y-x for x, y in zip(a, c))
    j = next((i for i, x in enumerate(u) if x), None)
    return j is not None and any(u[j]*y != v[j]*x for x, y in zip(u, v))

def horizontal(a, b, k):
    return (sum(b)-sum(a) == k and all(x <= y for x, y in zip(a, b))
            and all(b[i+1] <= a[i] for i in range(N-1)))

def packed(A, B, t, kind):
    d = B[0]+2
    inner = (d,)*3 + (2,)*3 + ((0, 0) if kind == "hook" else (1, 0))
    outer = tuple(d+x for x in A[:3])+tuple(2+x for x in B[:3])+(2, 1)
    return inner, t, outer

stats = {k: Counter() for k in ("hook", "cells")}
examples = {}
def test(A, B):
    prod = product(A, B)
    if A[0] <= 2 and B[0] <= 2:
        assert all(lr(A, B, r) == v for r, v in prod.items())
    A3, B3 = scale(A, 3), scale(B, 3)
    central_lr = {}
    for kind, stat in stats.items():
        tab = defaultdict(list)
        for r, v in prod.items():
            for t, lab, w in tails(r, kind):
                # Saturate at four only after accounting for the full contribution.
                q = tab[t]
                if len(q) < 4:
                    q.extend([lab]*min(4-len(q), v*w))
        for t, labs in tab.items():
            if len(labs) != 3:
                continue
            stat["base_three"] += 1
            if len(set(labs)) != 3 or not noncollinear(*labs):
                continue
            stat["qualified"] += 1
            t3 = scale(t, 3)
            def weight(L):
                r = L[:N]
                if r not in central_lr:
                    central_lr[r] = lr(A3, B3, r)
                if kind == "hook":
                    f = hook(r, t3, 3)
                else:
                    e = L[N:]
                    f = int(horizontal(r, e, 3) and horizontal(e, t3, 3))
                return central_lr[r], f
            center = add3(*labs)
            v, w = weight(center)
            assert v >= 1 and w >= 1
            stat[("central_factors", v, w)] += 1
            if kind not in examples or v*w > 1:
                sums = [add3(*z) for z in combinations_with_replacement(labs, 3)]
                assert len(set(sums)) == 10
                table = [(L, weight(L)) for L in sums]
                assert all(i*j > 0 for L, (i, j) in table)
                examples[kind] = (A[:3], B[:3], t, labs, (v, w))
                if v*w > 1:
                    print("COUNTEREXAMPLE", kind, "(lambda,mu,nu) =", packed(A,B,t,kind),
                          "A,B,t,base labels,central factors =", examples[kind],
                          "tripled table =", table, "H(3) >=", sum(i*j for L,(i,j) in table),
                          flush=True)
                    return True
    return False

start = monotonic()
pairs = 0
for width in range(1, 8):
    shapes = [pad((a,b,c)) for a in range(1,width+1)
              for b in range(1,a+1) for c in range(1,b+1)]
    for i, A in enumerate(shapes):
        for B in shapes[i:]:
            if B[0] != width:
                continue
            if monotonic()-start > 235:
                print("STOP before", A[:3], B[:3], "completed unordered pairs", pairs,
                      "stats", {k:dict(v) for k,v in stats.items()}, "examples", examples,
                      flush=True)
                raise SystemExit
            if test(A, B):
                raise SystemExit
            pairs += 1
    print("Complete max width", width, "unordered pairs", pairs,
          {k:dict(v) for k,v in stats.items()}, "seconds", round(monotonic()-start,1),
          flush=True)
    if width == 3:
        print("Rebuildable controls (A,B,t,base labels,central factors):", examples, flush=True)
```
