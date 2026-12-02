```python
from collections import Counter
from itertools import combinations
from random import Random
import numpy as np
from scipy.optimize import linear_sum_assignment

K = 3

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def setup(n):
    full = (1 << n) - 1
    # Bit U of sub[m] says that the left subset U is contained in m.
    sub = [1] * (full + 1)
    layers = [0] * (n - K)
    for u in range(1, full + 1):
        b = u & -u
        s = sub[u ^ b]
        sub[u] = s | (s << b)
        d = n - K - u.bit_count()
        if d >= 0:
            layers[d] |= 1 << u
    return full, sub, layers

def thin(n, ctx, order):
    full, sub, start = ctx
    rows = [full] * n
    cols = [full] * n
    layers = start.copy()
    # layers[d] marks U with |N(U)|-|U|-K=d, for 1<=|U|<=n-K.
    # Larger subsets automatically have full neighborhood if size n-K subsets do.
    for i, j in order:
        if rows[i].bit_count() == K+1 or cols[j].bit_count() == K+1:
            continue
        a, b = 1 << i, 1 << j
        z = full ^ cols[j]
        gain = sub[z | a] ^ sub[z]  # U losing exactly one neighbor if ij is deleted
        if gain & layers[0]:
            continue
        rows[i] ^= b
        cols[j] ^= a
        for d in range(1, len(layers)):
            move = gain & layers[d]
            layers[d-1] |= move
            layers[d] ^= move
    return rows, cols, layers[0]

def direct_hall(rows):
    n = len(rows)
    nb = [0] * (1 << n)
    for u in range(1, 1 << n):
        b = u & -u
        nb[u] = nb[u ^ b] | rows[b.bit_length()-1]
        if nb[u].bit_count() < min(n, u.bit_count()+K):
            return False
    return True

def optimize(rows, cols, tight, ctx, audit):
    n = len(rows)
    full, sub, _ = ctx
    forced = []
    cost = np.full((n, n), n+1, dtype=int)
    if audit:
        assert direct_hall(rows)
    for i, r in enumerate(rows):
        for j in bits(r):
            z = full ^ cols[j]
            critical = bool(tight & (sub[z | (1 << i)] ^ sub[z]))
            if audit:
                after = rows.copy()
                after[i] ^= 1 << j
                assert critical == (not direct_hall(after))
            if not critical:
                assert i == j  # thinning tried every off-diagonal edge
                forced.append(i)
            cost[i, j] = int(r.bit_count() == K+1 and cols[j].bit_count() == K+1)
    original = int(cost.diagonal().sum())
    for i in forced:
        c = cost[i, i]
        cost[i, :] = cost[:, i] = n+1
        cost[i, i] = c
    left, right = linear_sum_assignment(cost)
    assert list(left) == list(range(n)) and max(cost[left, right]) <= 1
    return int(cost[left, right].sum()), original, list(map(int, right)), forced

def certificate(rows, match):
    n = len(rows)
    full = (1 << n)-1
    inv = {j:i for i,j in enumerate(match)}
    adj = [sum(1 << inv[j] for j in bits(r) if j != match[i])
           for i,r in enumerate(rows)]
    arcs = [(i,j) for i,r in enumerate(adj) for j in bits(r)]
    cuts = [sum(1 << v for v in s) for t in range(K) for s in combinations(range(n), t)]
    def reach(i, s, edge=None):
        seen = work = 1 << i
        while work:
            b = work & -work
            work ^= b
            v = b.bit_length()-1
            r = adj[v]
            if edge is not None and edge[0] == v:
                r &= ~(1 << edge[1])
            new = r & ~(s | seen)
            seen |= new
            work |= new
        return seen
    for s in cuts:
        for i in bits(full ^ s):
            assert reach(i, s) == full ^ s
    witnesses = []
    for i,j in arcs:
        for s in cuts:
            if s & ((1 << i) | (1 << j)):
                continue
            r = reach(i, s, (i,j))
            if not (r >> j & 1):
                witnesses.append((i,j,s,r))
                break
        else:
            raise AssertionError(("redundant arc", i,j))
    degrees = [(r.bit_count(), sum(a >> i & 1 for a in adj)) for i,r in enumerate(adj)]
    assert (K,K) not in degrees
    print("ZERO: n, B row masks, matching =", n, rows, match)
    print("D out-masks, (out,in), strong deletion-set count =", adj, degrees, len(cuts))
    print("per arc (tail,head,deleted mask,reachable mask) =", witnesses, flush=True)

def experiment():
    for n in range(9,13):
        rng = Random(9131200+n)
        ctx = setup(n)
        edges = [(i,j) for i in range(n) for j in range(n) if i != j]
        if n % 3 == 0:
            ctrl = [(i,j) for i,j in edges
                    if i//3 != j//3 and j != (i+3)%n]
            rows, cols, t = thin(n, ctx, ctrl)
            ans = optimize(rows, cols, t, ctx, True)
            assert ans[0] == n and all(r.bit_count()==4 for r in rows)
            print("cycle control", n, "optimum", ans[0], flush=True)
        for mode in ("uniform", "degree-targeted", "two-block"):
            hist, improvement = Counter(), Counter()
            best = None
            for trial in range(2000):
                order = edges.copy()
                if mode == "uniform":
                    rng.shuffle(order)
                else:
                    p = list(range(n))
                    rng.shuffle(p)
                    split = rng.randint(4,n-4)
                    x = set(p[:split])  # target low-out vertices; complement target low-in
                    if mode == "degree-targeted":
                        # Delete low-low and high-high edges early, with variable strengths.
                        ll, hh = rng.uniform(.25,1.8), rng.uniform(.25,1.8)
                        order.sort(key=lambda e: rng.random() -
                                   (ll if e[0] in x and e[1] not in x else
                                    hh if e[0] not in x and e[1] in x else 0))
                    else:
                        # Plant a sparse interface without imposing any untested deletions.
                        block = x if trial % 2 else set(rng.sample(range(n), split))
                        cross, ll = rng.uniform(.6,2), rng.uniform(.2,1.2)
                        order.sort(key=lambda e: rng.random() -
                                   cross*((e[0] in block) != (e[1] in block)) -
                                   ll*(e[0] in x and e[1] not in x))
                rows, cols, t = thin(n, ctx, order)
                opt, orig, match, forced = optimize(rows, cols, t, ctx, trial == 0)
                hist[opt] += 1
                improvement[orig-opt] += 1
                key = (opt, orig, len(forced))
                if best is None or key < best[0]:
                    best = (key, rows, match, forced)
                if opt == 0:
                    certificate(rows, match)
                    return
            print(n, mode, "optimum:frequency", sorted(hist.items()),
                  "identity-minus-optimum:frequency", sorted(improvement.items()),
                  "best ((opt,id,forced count), B rows, match, forced diagonals)", best,
                  flush=True)

experiment()
```
