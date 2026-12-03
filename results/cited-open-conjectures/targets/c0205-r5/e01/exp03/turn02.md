```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from time import monotonic
import numpy as np
from scipy.optimize import linear_sum_assignment
import networkx as nx

starts = {
    11: (1301, 905, 166, 547, 198, 286, 616, 1137, 706, 1236, 1832),
    12: (2274, 3590, 1290, 1297, 2384, 897, 1984, 2108, 87, 401, 1129, 684),
}

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def direct(rows, m):
    n = len(rows)
    full = (1 << n)-1
    out = [sum(1 << v for v in range(n) if u != v and rows[u] >> m[v] & 1)
           for u in range(n)]
    def reach(u, S):
        q = seen = 1 << u
        while q:
            b = q & -q
            q ^= b
            z = out[b.bit_length()-1] & ~(S | seen)
            q |= z
            seen |= z
        return seen
    cnt = [0]*3
    sets = []
    for z in range(3):
        for t in combinations(range(n), z):
            S = sum(1 << i for i in t)
            sets.append(S)
            cnt[z] += all(reach(u, S) == full ^ S for u in indices(full ^ S))
    crit, noncrit = [], []
    for u in range(n):
        for v in indices(out[u]):
            out[u] ^= 1 << v
            for S in sets:
                if not (S & ((1 << u) | (1 << v))) and not (reach(u, S) >> v & 1):
                    crit.append((u, v, S))
                    break
            else:
                noncrit.append((u, v))
            out[u] ^= 1 << v
    deg = [(x.bit_count(), sum(y >> u & 1 for y in out)) for u, x in enumerate(out)]
    return cnt, crit, noncrit, deg

def parent(rows):
    # Exhibit a union of six disjoint perfect matchings from which this
    # state is reachable by legal deletions, not just by local switches.
    n = len(rows)
    f = nx.DiGraph()
    need = sum(6-x.bit_count() for x in rows)
    for i, x in enumerate(rows):
        f.add_edge(-1, i, capacity=6-x.bit_count())
        for j in range(n):
            if not (x >> j & 1):
                f.add_edge(i, n+j, capacity=1)
    for j in range(n):
        f.add_edge(n+j, -2, capacity=6-sum(x >> j & 1 for x in rows))
    val, flow = nx.maximum_flow(f, -1, -2)
    if val != need:
        return None
    P = np.array([[bool((rows[i] >> j & 1) or flow[i].get(n+j, 0))
                   for j in range(n)] for i in range(n)])
    parts = []
    for _ in range(6):
        a, b = linear_sum_assignment(~P)
        assert P[a, b].all()
        parts.append(b.tolist())
        P[a, b] = False
    assert not P.any()
    return parts

def search(n):
    rng = Random(774901+n)
    init = starts[n]
    rd = [x.bit_count() for x in init]
    cd = [sum(x >> j & 1 for x in init) for j in range(n)]
    highR = [i for i in range(n) if rd[i] > 4]
    highC = sum(1 << j for j in range(n) if cd[j] > 4)
    assert len(highR) + highC.bit_count() == n+1
    full = (1 << n)-1
    bits = 1 << np.arange(n)
    pop = np.array([x.bit_count() for x in range(1 << n)], dtype=np.int16)
    req = np.where((pop >= 1) & (pop <= n-3), pop+3, 0)
    interior = (pop >= 2) & (pop <= n-4)
    U = np.zeros(1 << n, dtype=np.int32)
    I = np.arange(n)
    allowmask = np.array([full if r > 4 else highC for r in rd])
    @lru_cache(maxsize=24000)
    def assess(rows):
        for i, row in enumerate(rows):
            b = 1 << i
            U[b:b+b] = U[:b] | row
        count = pop[U]
        if (count < req).any():
            return None
        tight = np.flatnonzero(interior & (count == req))
        disp = [0]*n
        heavy = 0
        for i in highR:
            d = rows[i] & highC
            heavy += d.bit_count()
            if d and len(tight):
                b = 1 << i
                t = tight[(tight & b) != 0]
                if len(t):
                    d &= int(np.bitwise_and.reduce(U[t ^ b]))
            disp[i] = d
        allowed = ((np.asarray(rows) & allowmask)[:, None] & bits) != 0
        dmat = (np.array(disp)[:, None] & bits) != 0
        _, m = linear_sum_assignment(np.where(allowed, 1-dmat.astype(int), n+2))
        if not allowed[I, m].all():
            return None
        gap = sum(x.bit_count() for x in disp)-int(dmat[I, m].sum())
        return gap, heavy, len(tight), tuple(map(int, m)), tuple(disp)

    def switch(rows):
        i, j = rng.sample(range(n), 2)
        a, b = rows[i], rows[j]
        left, right = a & ~b, b & ~a
        if not left or not right:
            return rows
        L, R = list(indices(left)), list(indices(right))
        k = 1
        if min(len(L), len(R)) >= 2 and rng.random() < 0.17:
            k = rng.randint(2, min(len(L), len(R)))
        mask = sum(1 << v for v in rng.sample(L, k)+rng.sample(R, k))
        tmp = list(rows)
        tmp[i] ^= mask
        tmp[j] ^= mask
        return tuple(tmp)

    def energy(st):
        gap, heavy, tight = st[:3]
        return gap + 0.055*heavy - 0.017*min(tight, 50)

    initial = assess(init)
    best, bst = init, initial
    elite = {init: energy(initial)}
    hist = Counter()
    proposals = admissible = accepted = epochs = 0
    start = monotonic()
    while epochs < 1500 and monotonic()-start < 118 and bst[0]:
        rows = (init if epochs % 19 == 0 else
                best if epochs % 4 == 0 else rng.choice(tuple(elite)))
        st = assess(rows)
        E = energy(st)
        epochbest = rows
        epochE = E
        length = rng.randrange(350, 750)
        T0 = rng.choice((0.55, 0.85, 1.25, 1.8))
        for step in range(length):
            rows2 = switch(rows)
            if rows2 == rows:
                continue
            proposals += 1
            st2 = assess(rows2)
            if st2 is None:
                continue
            admissible += 1
            E2 = energy(st2)
            T = T0 * (0.08 ** (step/length))
            if E2 > E and rng.random() >= np.exp((E-E2)/T):
                continue
            rows, st, E = rows2, st2, E2
            accepted += 1
            if E < epochE:
                epochbest, epochE = rows, E
            if st[0] < bst[0] or (st[0] == bst[0] and E < energy(bst)):
                best, bst = rows, st
                if not bst[0]:
                    break
        elite[epochbest] = epochE
        if len(elite) > 18:
            del elite[max(elite, key=elite.get)]
        hist[assess(epochbest)[0]] += 1
        epochs += 1
    gap, heavy, nt, m, d = bst
    six = parent(best)
    cnt, crit, noncrit, deg = direct(best, m)
    off = {(i, j) for i in range(n) for j in range(n) if i != j and d[i] >> m[j] & 1}
    assert cnt == [1, n, n*(n-1)//2] and off == set(noncrit) and gap == len(noncrit)
    assert (3, 3) not in deg and sum(a > 3 and b > 3 for a, b in deg) == 1
    assert six is not None
    print("n", n, "seed", 774901+n, "epochs", epochs, "proposed", proposals,
          "admissible", admissible, "accepted", accepted, "epoch best gaps",
          sorted(hist.items()), flush=True)
    print("best gap", gap, "initial gap", initial[0], "HH entries", heavy,
          "interior tight sets", nt, "dispensable masks", d,
          "B row masks", best, "matching", m, flush=True)
    print("six perfect matchings of parent", six, flush=True)
    print("strong counts by deletion size", cnt, "critical arc count", len(crit),
          "noncritical arcs", noncrit, "(out,in) degrees", deg, flush=True)
    if gap == 0:
        print("critical witnesses (u,v,S_mask)", crit, flush=True)
    return gap

for n in (11, 12):
    if search(n) == 0:
        break
```
