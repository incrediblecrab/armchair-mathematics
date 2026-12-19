```python
from math import comb
from time import monotonic
from collections import Counter
import numpy as np
from pysat.solvers import Minicard

def cube(n):
    x = np.arange(1 << n, dtype=np.int32)
    k = np.fromiter((i.bit_count() for i in range(1 << n)), np.int16)
    P = np.column_stack([k[x & ((1 << d) - 1)] for d in range(n + 1)])
    return x, k, P

def left(x, n):
    for i in range(n - 1):
        if (x >> i) & 3 == 2:
            yield x ^ (3 << i)

# Independent oracle: generate ideals by actual shifts, then minimize the two
# quantities from the definitions over their Cartesian products.
checked = 0
for n in range(1, 9):
    x, k, P = cube(n)
    ideals = []
    for a in range(1 << n):
        s = {a}
        for b in left(a, n):
            s.update(ideals[b])
        ideals.append(sorted(s))
    def oracle(C):
        rows = np.stack([C[s, :].min(axis=0) for s in ideals])
        return np.column_stack([rows[:, s].min(axis=1) for s in ideals])
    I = np.zeros((len(x), len(x)), dtype=np.int16)
    for d in range(n + 1):
        I = np.maximum(I, P[:, d, None] + P[None, :, d] - d)
    Z = n - k[:, None] - k[None, :] + I
    assert np.array_equal(I, oracle(k[np.bitwise_and.outer(x, x)])), n
    assert np.array_equal(Z, oracle(k[((1 << n) - 1) ^ np.bitwise_or.outer(x, x)])), n
    checked += len(x) ** 2
print("Ideal oracle: both minima agree on", checked, "ordered pairs, including self-pairs.", flush=True)

def factor(m, t):
    a = m - (m - t) % 2
    return (1 << (m - a)) * sum(comb(a, j) for j in range((a + t) // 2, a + 1))

def benchmark(n, p, q):
    sizes = {m: factor(m, p) * factor(n - m, q) for m in range(p, n - q + 1)}
    M = max(sizes.values())
    splits = [m for m in sizes if sizes[m] == M]
    cores = sorted({(m - (m-p) % 2, n-m - (n-m-q) % 2) for m in splits})
    return M, splits, cores

def certify(n, p, q, M, chosen, P, k):
    chosen = set(chosen)
    for a in chosen:
        assert all(b in chosen for b in left(a, n))
    nonmax = {b for a in chosen for b in left(a, n)}
    G = sorted(chosen - nonmax)
    union, todo = set(G), list(G)
    while todo:
        for b in left(todo.pop(), n):
            if b not in union:
                union.add(b)
                todo.append(b)
    assert union == chosen and len(union) >= M + 1
    mi, mz, pairs = n, n, 0
    for i, a in enumerate(G):
        B = G[i:]
        I = (P[a] + P[B] - np.arange(n + 1)).max(axis=1)
        Z = n - int(k[a]) - k[B] + I
        assert np.all(I >= p) and np.all(Z >= q)
        mi, mz = min(mi, int(I.min())), min(mz, int(Z.min()))
        pairs += len(B)
    print("CERTIFICATE", dict(n=n, p=p, q=q, M=M, union=len(union),
          generator_pairs=pairs, min_ones=mi, min_zeros=mz,
          generators_bit0_is_coordinate1=[hex(a) for a in G]), flush=True)

def small_sat(n, p, q, M, V, k, P):
    vals = V.tolist()
    idx = {a: i for i, a in enumerate(vals, 1)}
    T = P[V]
    levels = k[V]
    d = np.arange(n + 1, dtype=np.int16)
    with Minicard() as s:
        for i, a in enumerate(vals, 1):
            for b in left(a, n):
                s.add_clause([-i, idx[b]])
            I = (T[i:] + T[i-1] - d).max(axis=1)
            bad = (I < p) | (n - levels[i-1] - levels[i:] + I < q)
            for j in np.flatnonzero(bad):
                s.add_clause([-i, -(i + 1 + int(j))])
        s.add_atmost([-i for i in range(1, len(vals) + 1)], len(vals) - M - 1)
        s.conf_budget(3000)
        ans = s.solve_limited()
        if ans is True:
            chosen = [vals[i-1] for i in s.get_model() if 1 <= i <= len(vals)]
            certify(n, p, q, M, chosen, P, k)
            return "SAT"
        return "UNSAT" if ans is False else "CONFLICT_BUDGET"

start = monotonic()
for n in range(14, 19):
    x, k, P = cube(n)
    si = (2 * P - np.arange(n + 1, dtype=np.int16)).max(axis=1)
    sz = n - 2*k + si
    jobs = []
    for p in range(2, n//2 + 1):
        for q in range(p, n-p + 1):
            M, splits, cores = benchmark(n, p, q)
            priority = (p == q, len(cores) < 2, len(splits) < 2, p+q, p)
            jobs.append((priority, p, q, M, splits, cores))
    print("n =", n, "asymmetric ties with distinct effective cores:",
          [(p,q,M,cores) for _,p,q,M,_,cores in jobs if p < q and len(cores) > 1],
          "asymmetric raw split ties:", sum(p < q and len(ss) > 1 for _,p,q,_,ss,_ in jobs),
          flush=True)
    stats, nontrivial, deferred = Counter(), [], []
    for _, p, q, M, splits, cores in sorted(jobs):
        V = x[(si >= p) & (sz >= q)]
        assert len(V) >= M
        if len(V) == M:
            status = "UNSAT_SELF_BOUND"
        elif len(V) > 450 or monotonic() - start > 210:
            status = "DEFERRED"
        else:
            status = small_sat(n, p, q, M, V, k, P)
            nontrivial.append((p, q, M, len(V), status))
        stats[status] += 1
        if status == "DEFERRED":
            deferred.append((p,q,M,len(V),splits))
        if status == "SAT":
            raise SystemExit
    print("status counts", dict(stats))
    print("SAT runs (p,q,M,self-survivors,status):", nontrivial)
    print("first deferred by tie priority (p,q,M,self-survivors,raw left sizes):",
          deferred[:5], flush=True)
```
