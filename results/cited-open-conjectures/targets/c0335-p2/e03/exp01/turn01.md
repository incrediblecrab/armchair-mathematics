```python
from functools import cache
from collections import Counter

K = 10**12  # All spectral interval endpoints printed below are integers divided by K.

def degrees(p):
    d = [1] * len(p)
    d[0] = 0
    for v in p[1:]:
        d[v] += 1
    return tuple(sorted(d, reverse=True))

def greedy(d):
    p = [-1]
    for i, a in enumerate(d):
        assert i < len(p)
        p.extend([i] * (a - int(i != 0)))
    assert len(p) == len(d)
    return p

def complete(n, delta):
    q, r = divmod(n - 2, delta - 1)
    d = [delta] * q + ([1 + r] if r else [])
    return greedy(d + [1] * (n - len(d)))

def Dx(p, x):
    # Moving from parent to child shortens distances to its subtree by one
    # and lengthens all other distances by one.
    b = x.copy()
    root = 0
    for i in range(len(p) - 1, 0, -1):
        root += b[i]
        b[p[i]] += b[i]
    y = [root]
    for i in range(1, len(p)):
        y.append(y[p[i]] + b[0] - 2*b[i])
    return y

def bounds(p, m=32):
    x = [1] * len(p)
    for _ in range(m):
        x = Dx(p, x)
    y = Dx(p, x)
    return (min(K*a//b for a, b in zip(y, x)),
            max((K*a+b-1)//b for a, b in zip(y, x)))

def centroid_codes(p):
    n = len(p)
    adj = [[] for _ in p]
    s = [1] * n
    for i in range(n-1, 0, -1):
        j = p[i]
        adj[j].append(i)
        adj[i].append(j)
        s[j] += s[i]
    def code(v, par):
        return tuple(sorted(code(w, v) for w in adj[v] if w != par))
    return frozenset(code(v, -1) for v in range(n)
                     if 2*(n-s[v]) <= n and
                     all(2*s[w] <= n for w in adj[v] if w != p[v]))

def parents(shape):
    p = []
    def visit(sh, par):
        i = len(p)
        p.append(par)
        for child in sh:
            visit(child, i)
    visit(shape, -1)
    return p

@cache
def parts(t, k, h):
    # Descending positive parts, at most k, each at most h.
    if not t:
        return ((),)
    if not k or k*h < t:
        return ()
    return tuple((a,) + tail
                 for a in range((t+k-1)//k, min(t, h)+1)
                 for tail in parts(t-a, k-1, a))

def under_wiener(n, delta, cap):
    half = n//2
    sizes = [*range(1, half+1), n]
    F, opts = {1: 0}, {1: [(0, ())]}
    for s in sizes[1:]:
        ps = parts(s-1, delta if s == n else delta-1, min(half, s-1))
        opts[s] = sorted((sum(a*(n-a) + F[a] for a in P), P) for P in ps)
        F[s] = opts[s][0][0]
    if F[n] > cap:
        return

    # Propagate the largest excess above F[a] any ancestor can afford.
    slack = {n: cap-F[n]}
    for s in reversed(sizes):
        if s not in slack:
            continue
        for base, P in opts[s]:
            rem = F[s] + slack[s] - base
            if rem < 0:
                break
            for a in P:
                slack[a] = max(slack.get(a, -1), rem)

    catalog = {}
    def generate(s):
        for base, P in opts[s]:
            rem = F[s] + slack[s] - base
            if rem < 0:
                break
            buf = []
            def fill(j, first, left):
                if j == len(P):
                    if s == n and 2*P[0] == n:
                        # Two centroids: keep just one ordering of the two halves.
                        if buf[0] < tuple(sorted(buf[1:])):
                            return
                    yield slack[s]-left, tuple(sorted(buf))
                    return
                a = P[j]
                ls = catalog[a]
                repeated = j+1 < len(P) and P[j+1] == a
                for i in range(first, len(ls)):
                    extra, sh = ls[i]
                    if extra > left:
                        break
                    buf.append(sh)
                    yield from fill(j+1, i if repeated else 0, left-extra)
                    buf.pop()
            yield from fill(0, 0, rem)

    for s in sizes[:-1]:
        if s in slack:
            catalog[s] = sorted(generate(s))
    for excess, sh in generate(n):
        yield F[n]+excess, sh

old_comp = (5,)*12 + (4,)*2 + (1,)*42

def setup(n, delta):
    c = complete(n, delta)
    cb = bounds(c)
    ds = degrees(c)
    trial = []
    for a in set(ds):
        for b in set(ds):
            if a < b+2:
                continue
            d = list(ds)
            d.remove(a)
            d.remove(b)
            d = tuple(sorted(d+[a-1, b+1], reverse=True))
            if d[0] != delta or ((n, delta) == (56, 5) and d == old_comp):
                continue
            trial.append(bounds(greedy(d))[1]-cb[0])
    return (min(trial, default=10**20), n, delta, c, cb)

def run(n, delta, c, cb):
    U = cb[1]+1
    H = U + K//2  # Also certify competitors within 1/2 of C, not just winners.
    wcap = (n*H-1)//(2*K)
    wcap0 = (n*U-1)//(2*K)
    c_codes = centroid_codes(c)
    cds = degrees(c)
    bfs_codes = {cds: c_codes}
    counts = Counter()
    seen_c = 0
    ranked = []
    for W, sh in under_wiener(n, delta, wcap):
        if sh in c_codes:
            seen_c += 1
            assert 2*W == sum(Dx(c, [1]*n))
            continue
        p = parents(sh)
        assert len(p) == n
        ds = degrees(p)
        if ds[0] != delta:
            continue
        if (n, delta) == (56, 5) and ds in (cds, old_comp):
            continue
        t = Dx(p, [1]*n)
        assert sum(t) == 2*W
        z = sum(a*a for a in t)*K*K
        counts["Wwide"] += 1
        counts["W"] += int(W <= wcap0)
        if z >= n*H*H:
            continue
        counts["Swide"] += 1
        tight = z < n*U*U
        counts["S"] += int(tight)
        if ds not in bfs_codes:
            bfs_codes[ds] = centroid_codes(greedy(ds))
        nonbfs = sh not in bfs_codes[ds]
        counts["nonBFS_S"] += int(nonbfs and tight)
        lo, hi = bounds(p)
        lc, uc = cb
        for m in (64, 128):
            if hi < lc or lo > uc:
                break
            lo, hi = bounds(p, m)
            lc, uc = bounds(c, m)
        if hi < lc:
            print("WINNER n,delta", n, delta, "edges", list(enumerate(p))[1:],
                  "U(T),L(C) in units 1/K", hi, lc, flush=True)
            raise SystemExit
        if lo <= uc:
            raise ArithmeticError(("unresolved", n, delta, p, lo, hi, lc, uc))
        if lo-uc <= K//2:
            ranked.append((lo-uc, hi-lc, n, delta, nonbfs, W, p, lo, hi, lc, uc))
    assert seen_c == 1, (n, delta, seen_c)
    return counts, ranked

jobs = [setup(n, d) for d, start in ((4,18), (5,27)) for n in range(start,61)]
# In similarly small-gap cases, do the smaller enumerations first.
jobs.sort(key=lambda j: (j[0]//(K//40), j[1], j[0]))
results, near = {}, []
for _, n, d, c, cb in jobs:
    count, ranked = run(n, d, c, cb)
    results[n, d] = count
    near.extend(ranked)
    if len(results) % 10 == 0:
        print("completed", len(results), "last (n,delta)", (n,d), flush=True)

for d in (4,5):
    rows = sorted((n,a) for (n,dd),a in results.items() if dd == d)
    print("delta", d, "exhausted n", [n for n,_ in rows],
          "(56,5 excludes both previously exhausted sequences)")
    print("totals", dict(sum((a for _,a in rows), Counter())))
    print("per n (W survivors, transmission survivors) at tight cutoff:",
          [(a["W"],a["S"]) for _,a in rows])
print("new sequences only at (56,5):", dict(results[56,5]))
print("All gap and radius endpoints below have denominator", K)
for label, predicate in (("all tested alternatives", lambda e: True),
                         ("non-BFS only", lambda e: e[4])):
    group = sorted((e for e in near if predicate(e)), key=lambda e:e[1])
    print(label, "closest cases (gapLo,gapHi,n,delta,nonBFS,W):",
          [e[:6] for e in group[:8]])
    if group:
        e = group[0]
        print("best parent list rooted at vertex 0:", e[6],
              "Tlo,Thi,Clo,Chi:", e[7:],
              "lower bound on every other gap:",
              min([K//2]+[v[0] for v in group[1:]]))
```
