```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "1"

import itertools
import math
import random
import time
from collections import Counter
import numpy as np
from scipy.optimize import minimize

rng = random.Random(731193)
deadline = time.monotonic() + 248
stats = Counter()
best = {}
best_weighted = None
hit = None

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def clean(p, D, hist):
    p = {s: int(v) for s, v in p.items() if v}
    g = math.gcd(D, *p.values())
    D //= g
    used = 0
    for s in p:
        used |= s
    ix = list(bits(used))
    n = len(ix)
    if n < used.bit_length():
        mp = {j: 1 << k for k, j in enumerate(ix)}
        p = {sum(mp[j] for j in bits(s)): v for s, v in p.items()}
    neg = sum(1 << i for i in range(n) if p.get(1 << i, 0) < 0)
    p = {s: (-v if (s & neg).bit_count() % 2 else v) // g for s, v in p.items()}
    assert all(s.bit_count() % 2 for s in p)
    assert sum(c*c for c in p.values()) == D*D
    d = max(s.bit_count() for s in p)
    A = sum(p.get(1 << i, 0) for i in range(n))
    return p, D, n, d, A, hist

def profile(t):
    p, D, n, d, A, _ = t
    # Distinguish even gates with the same level histograms by local incidence.
    rows = []
    top = [s for s in p if s.bit_count() == d]
    for i in range(n):
        I = 1 << i
        rows.append((p.get(I, 0), sum(bool(s & I) for s in top)))
    return (D, n, d, A, tuple(sorted(rows)), len(p))

def fwht(v):
    v = list(v)
    k = 1
    while k < len(v):
        for i in range(0, len(v), 2*k):
            for j in range(i, i+k):
                a, b = v[j], v[j+k]
                v[j], v[j+k] = a+b, a-b
        k *= 2
    return v

def table(v, name):
    p = {}
    for s, c in enumerate(fwht(v)):
        if c:
            p[s if s.bit_count() % 2 else s | len(v)] = c
    return clean(p, len(v), (name,))

def pack(w):
    n = 2*w - 1
    D = 2**(w-1)
    p = Counter({1 << n: D})
    for i in range(n):
        S = sum(1 << ((i+j) % n) for j in range(w))
        t = S
        while True:
            s = t if t.bit_count() % 2 else t | (1 << n)
            p[s] -= (-1)**((t & ~(1 << i)).bit_count())
            if not t:
                break
            t = (t-1) & S
    return clean(p, D, ("pack"+str(w),))

def orbit11(mask):
    sizes = (3, 3, 1, 1, 3)
    ks = itertools.product(*(range(s+1) for s in sizes))
    rev = lambda k: tuple(s-x for s, x in zip(sizes, k))
    reps = [k for k in ks if k < rev(k)]
    values = {}
    for j, k in enumerate(reps):
        values[k] = 1 - 2*((mask >> j) & 1)
        values[rev(k)] = -values[k]
    v = []
    for x in range(2048):
        ks = []
        for s in sizes:
            ks.append((x & ((1 << s)-1)).bit_count())
            x >>= s
        v.append(values[tuple(ks)])
    return table(v, hex(mask))

def glue(t, u, i, j, overlap):
    p, D, n, _, _, h = t
    q, E, m, _, _, k = u
    fm = {a: b for b, a in enumerate((a for a in range(n) if a != i), 1)}
    if i < n:
        fm[i] = 0
    free = sorted(set(fm.values()) - {0})
    rng.shuffle(free)
    nb = max(free+[0])+1
    gm = {}
    if j < m:
        gm[j] = 0
    order = [a for a in range(m) if a != j]
    rng.shuffle(order)
    for a in order:
        if overlap and free:
            gm[a] = free.pop()
        else:
            gm[a] = nb
            nb += 1
    twist = 1 | (1 << nb)
    V = math.lcm(D, E)
    ret = Counter()
    for dic, mp, sign, scale in ((p, fm, 1, V//D), (q, gm, -1, V//E)):
        for s, c in dic.items():
            r = sum(1 << mp[a] for a in bits(s))
            ret[r] += c*scale
            ret[r ^ twist] += sign*c*scale
    return clean(ret, 2*V, (("glue", h, k, i, j, tuple(sorted(gm.items())), nb),))

def fold(t, i, j, b):
    p, D, n, d, A, h = t
    I, J = 1 << i, 1 << j
    ret = Counter()
    for s, c in p.items():
        ret[s ^ I ^ J if s & J else s] += b*c if s & J else c
    return clean(ret, D, h+(("fold", i, j, b),))

def route(t, i, j, k, b, e):
    # Replace the old pair by (U,V) where U+V=x_i+x_j,
    # U-V=e*x_k*(1-x_i*x_j), UV=x_i*x_j. Reflect V by b.
    # An existing control k, unlike a fresh one, can combine two moves
    # that separately exceed the degree budget.
    p, D, n, d, A, h = t
    I, J, K = 1 << i, 1 << j, 1 << k
    ret = Counter()
    roots = set()
    for s, c in p.items():
        a = s & (I | J)
        if a == 0 or a == (I | J):
            ret[s] += 2*c*(b if a else 1)
        else:
            roots.add(s ^ a)
    for r in roots:
        x, y = p.get(r | I, 0), b*p.get(r | J, 0)
        ret[r | I] += x+y
        ret[r | J] += x+y
        ret[r ^ K] += e*(x-y)
        ret[(r ^ K) | I | J] -= e*(x-y)
    return clean(ret, 2*D, h+(("route", i, j, k, b, e),))

def record(t):
    global hit
    p, D, n, d, A, h = t
    if d not in best or A*best[d][1] > best[d][0]*D:
        best[d] = A, D, n, h
    if A*A > d*D*D:
        hit = (t, [1]*n, A, d)

def weights(t):
    global best_weighted, hit
    p, D, n, d, A, h = t
    ids = [i for i in range(n) if p.get(1 << i)]
    if not ids:
        return
    mask = sum(1 << i for i in ids)
    masks = sorted({s & mask for s in p}, key=int.bit_count, reverse=True)
    if masks[0] == mask:
        return
    rows = []
    for s in masks:
        if not any((s | r) == r for r in rows):
            rows.append(s)
    B = np.array([[(s >> i) & 1 for i in ids] for s in rows], dtype=float)
    a = np.array([p[1 << i]/D for i in ids])
    x = np.full(len(ids), 1/math.sqrt(max(r.bit_count() for r in rows)))
    active = set(np.argsort(-(B @ (x*x)))[:12])
    for _ in range(10):
        M = B[sorted(active)]
        res = minimize(lambda v: -a@v, x, jac=lambda v: -a, method="SLSQP",
            bounds=[(0, 1)]*len(ids), options={"maxiter": 60, "ftol": 1e-10},
            constraints=[dict(type="ineq", fun=lambda v: 1-M@(v*v),
                              jac=lambda v: -2*M*v)])
        x = res.x
        viol = B @ (x*x)
        bad = np.flatnonzero(viol > 1+1e-8)
        add = set(bad[np.argsort(-viol[bad])[:12]]) - active
        if not add:
            break
        active.update(add)
    w = [0]*n
    for i, v in zip(ids, x):
        w[i] = max(0, round(float(v)*10**6))
    cost = max(sum(w[i]**2 for i in bits(s)) for s in p)
    val = sum(p.get(1 << i, 0)*w[i] for i in ids)
    if not cost:
        return
    stats["weighted candidates"] += 1
    ratio = val/(D*math.sqrt(cost))
    if n >= 8 and (best_weighted is None or ratio > best_weighted[0]):
        best_weighted = ratio, n, d, A, D, h, tuple(w)
    if val*val > D*D*cost:
        hit = t, w, val, cost

def actions(t, cap, noise):
    p, D, n, d, A, _ = t
    N = n+2
    a = np.array([p.get(1 << l, 0) for l in range(N)], dtype=np.int64)
    Q = np.zeros((N, N, N), dtype=np.int64)
    for s, c in p.items():
        if s.bit_count() == 3:
            for i, j, k in itertools.permutations(bits(s)):
                Q[i, j, k] = c
    top = {s: c for s, c in p.items() if s.bit_count() == d}
    out = []
    for j in range(1, n+1):
        for i in range(j):
            I, J = 1 << i, 1 << j
            x, y = int(a[i]), int(a[j])
            for b in (1, -1):
                if j == n and b == -1:
                    continue
                if j < n:
                    v = abs(x+b*y) + int(np.abs(a+b*Q[i, j]).sum())-x-y
                    out.append((v/D + rng.random()*noise, v, D, t, fold, (i,j,b)))
                if n >= 30 or len(p) > 1600:
                    continue
                fresh = max(n, j+1)
                allow = ((1 << (fresh+1))-1) ^ I ^ J
                if d+2 > cap:
                    for s, c in top.items():
                        z = s & (I | J)
                        if (z == I or z == J) and c != b*top.get(s ^ I ^ J, 0):
                            allow &= s ^ z
                            if not allow:
                                break
                if not allow:
                    continue
                delta = Q[i]-b*Q[j]
                np.fill_diagonal(delta, x-b*y)
                delta[:, i] = 0
                delta[:, j] = 0
                for e in (1, -1):
                    v = np.abs(2*a[None, :] + e*delta).sum(axis=1)
                    v += 2*(abs(x+b*y)-x-y)
                    for k in bits(allow):
                        numer = int(v[k])
                        out.append((numer/(2*D)+rng.random()*noise, numer, 2*D,
                                    t, route, (i,j,k,b,e)))
    return out

base = [pack(5), pack(7)]
for n in (1, 3, 5, 7, 9):
    base.append(table([1 if 2*x.bit_count() < n else -1 for x in range(1 << n)],
                      "maj"+str(n)))
for n, m in ((6, 0x7ff8eca8eac8e001), (6, 0x8007135715371ffe),
             (4, 0x1be4), (5, 0x7eeefac0)):
    base.append(table([1-2*((m >> x) & 1) for x in range(1 << n)], hex(m)))
for m in (0xeee6eee0e8808880dff0d0094000d000, 0xffecfeecc880c080fdb0808108008001):
    base.append(orbit11(m))
print("orbit starting points (n,d,numerator,denominator):",
      [(t[2],t[3],t[4],t[1]) for t in base[-2:]], flush=True)

seeds = list(base)
for _ in range(120):
    t = rng.choice(base[:1]*4+base)
    u = rng.choice(base[:1]*4+base)
    v = glue(t,u,rng.randrange(t[2]+1),rng.randrange(u[2]+1),rng.randrange(2))
    if v[3] <= 11 and len(v[0]) <= 1350:
        seeds.append(v)
seeds = list({profile(t):t for t in seeds}.values())
optimized = set()
for t in seeds:
    record(t)
    if hit:
        break
    weights(t)
    optimized.add(profile(t))
    if hit:
        break

caps = (7,9,7,5,9,11)
epoch = 0
while not hit and time.monotonic() < deadline:
    cap = caps[epoch % len(caps)]
    epoch += 1
    pool = [t for t in seeds if t[3] <= cap]
    beam = sorted(pool, key=lambda t:t[4]/t[1]+rng.random()*.65, reverse=True)[:5]
    visited = {profile(t) for t in beam}
    noise = rng.choice([.035, .065, .12])
    for depth in range(10):
        if time.monotonic() >= deadline or hit:
            break
        choices = []
        for t in beam:
            choices.extend(actions(t, cap, noise))
            if time.monotonic() >= deadline:
                break
        choices.sort(key=lambda c:-c[0])
        nxt = []
        for _, num, den, t, move, args in choices[:1800]:
            v = move(t,*args)
            assert v[3] <= cap and v[4]*den == num*v[1], (move.__name__,args,v[1:5],num,den)
            key = profile(v)
            if key in visited:
                continue
            visited.add(key)
            stats[move.__name__+" accepted"] += 1
            record(v)
            nxt.append(v)
            if hit or len(nxt) == 6:
                break
        if not nxt or hit:
            break
        for t in nxt[:3]:
            key = profile(t)
            if key not in optimized:
                optimized.add(key)
                weights(t)
                if hit:
                    break
        beam = nxt
        if depth % 3 == 2:
            beam.append(rng.choice(pool))
        stats["beam rounds"] += 1

print("seeds", len(seeds), "stats", dict(stats))
for d, (A,D,n,h) in sorted(best.items()):
    print("degree", d, "L", A, "/", D, "arity", n, "history", h)
print("best weighted", best_weighted)
if hit:
    t, w, val, cost = hit
    print("STRICT", t[1:], "weights", w, "val", val, "cost", cost,
          "spectrum", sorted(t[0].items()))
```
