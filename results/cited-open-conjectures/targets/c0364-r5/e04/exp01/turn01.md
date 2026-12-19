```python
from collections import Counter
from itertools import product
from math import comb

def extensions(mu, added):
    # All partitions nu containing mu with exactly 'added' additional cells.
    def visit(i, left, prefix):
        hi = mu[i] + left
        if prefix:
            hi = min(hi, prefix[-1])
        if i == len(mu) - 1:
            if mu[i] + left <= hi:
                yield prefix + (mu[i] + left,)
            return
        for v in range(mu[i], hi + 1):
            yield from visit(i + 1, left - (v - mu[i]), prefix + (v,))
    yield from visit(0, added, ())

def lr(lam, mu, nu, M):
    # Direct LR rule: skew M*nu / M*mu, content M*lam, lattice reading word.
    cap = [M*x for x in lam if x]
    cells = [(r, c) for r in range(len(nu))
             for c in range(M*nu[r], M*mu[r], -1)]
    assert len(cells) == sum(cap)
    pos = {p: i for i, p in enumerate(cells)}
    above = [pos.get((r-1, c), -1) for r, c in cells]
    right = [pos.get((r, c+1), -1) for r, c in cells]
    word = [0]*len(cells)
    used = [0]*len(cap)

    def visit(i):
        if i == len(cells):
            return 1
        lo = word[above[i]] + 1 if above[i] >= 0 else 0
        hi = word[right[i]] if right[i] >= 0 else len(cap)-1
        count = 0
        for j in range(lo, hi+1):
            if used[j] == cap[j] or (j and used[j-1] <= used[j]):
                continue
            word[i] = j
            used[j] += 1
            count += visit(i+1)
            used[j] -= 1
        return count
    return visit(0)

def slice_data(a, b, mu, nu):
    delta = tuple(x-b for x in nu)
    L = tuple(map(max, mu, delta))
    w = tuple(min(mu[i-1], delta[i-1]) - L[i] for i in range(1, len(mu)))
    return w, a + sum(mu) - sum(L)

def box(w, s, M):
    if min(w) < 0 or not 0 <= s <= sum(w):
        return 0
    q = M*min(s, sum(w)-s)
    f = [1] + [0]*q
    for v in w:
        if v:
            g, acc, span = [], 0, M*v+1
            for j in range(q+1):
                acc += f[j] - (f[j-span] if j >= span else 0)
                g.append(acc)
            f = g
    return f[q]

stats = Counter()
samples = {}
for n in range(2, 6):
    for gaps in product(range(3), repeat=n-1):
        mu = tuple(sum(gaps[i:]) for i in range(n))
        for a, b in product((1, 2), repeat=2):
            lam = (a+b,) + (b,)*(n-2) + (0,)
            for nu in extensions(mu, sum(lam)):
                w, s = slice_data(a, b, mu, nu)
                F = lr(lam, mu, nu, 1)
                assert F == box(w, s, 1), (lam, mu, nu, w, s, F)
                stats[n, "unit comparisons"] += 1
                if F and nu[-1] < b:
                    stats[n, "positive with signed delta"] += 1
                if F != 3:
                    continue
                k = sum(v > 0 for v in w)
                assert k in (2, 3), (lam, mu, nu, w, s)
                law = "segment" if k == 2 else "triangle"
                stats[n, law] += 1
                for M in range(2, 7):
                    target = 2*M+1 if k == 2 else comb(M+2, 2)
                    assert box(w, s, M) == target, (lam, mu, nu, w, s, M)
                    if M == 2 or (M == 3 and stats[n, law] <= 3):
                        actual = lr(lam, mu, nu, M)
                        assert actual == target, (lam, mu, nu, M, actual, target)
                        stats[n, f"direct scale {M} hits"] += 1
                if nu != tuple(x+b for x in mu):
                    samples.setdefault(law, (lam, mu, nu, w, s))
    print("rank", n, {key: v for (rank, key), v in stats.items() if rank == n},
          flush=True)

print("noncentral examples (lambda,mu,nu,widths,s):", samples)
for r in (3, 4):
    for t in (1, 2, 7, 31):
        n = r*t + 1
        lam = (2,) + (1,)*(n-2) + (0,)
        mu = tuple(r - i//t for i in range(n))
        nu = tuple(x+1 for x in mu)
        w, s = slice_data(1, 1, mu, nu)
        assert s == 1 and w == tuple(int(i % t == 0) for i in range(1, n))
        counts = tuple(box(w, s, M) for M in range(1, 7))
        assert counts == tuple(comb(M+r-1, r-1) for M in range(1, 7))
        direct = tuple(lr(lam, mu, nu, M) for M in (1, 2)) if t <= 2 else ()
        assert not direct or direct == counts[:2]
        print("r,t,n =", (r, t, n), "slice M=1..6:", counts, "direct LR:", direct)
```
