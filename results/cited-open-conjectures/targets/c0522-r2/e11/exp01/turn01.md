```python
import time, random
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

rng = random.Random(610524)
start = time.monotonic()
X, Y = (1 << 12) - 1, ((1 << 12) - 1) << 12
ALL = X | Y
blocks = [list(range(5)), list(range(5, 12)), list(range(12, 17)), list(range(17, 24))]
part = {v: i for i, B in enumerate(blocks) for v in B}
E = [(u, v) for v in range(24) for u in range(v)
     if part[u] == part[v] or u // 12 != v // 12]
idx = {e: i + 1 for i, e in enumerate(E)}
bits = [(1 << u) | (1 << v) for u, v in E]
inc = [[i for i, e in enumerate(E, 1) if v in e] for v in range(24)]

def layer(n, k):
    h = n // 2
    a = np.fromiter((i.bit_count() for i in range(1 << h)), np.uint8)
    return np.flatnonzero((a[:, None] + a[None, :] == k).ravel()).astype(np.int32)

mixed = layer(24, 12)
mixed = mixed[(mixed != X) & (mixed != Y)]
ten = layer(22, 10)
assert len(mixed) == 2704154 and len(ten) == 646646

# Arithmetic mod 65536 is exact on the layers we read: P(12-set) <= 11!! = 10395.
def counts(edges):
    p = np.zeros(1 << 24, dtype=np.uint16)
    p[0] = 1
    for u, v in sorted(edges, key=lambda e: e[1]):
        h, w = 1 << v, 1 << u
        p[h:2*h].reshape(-1, 2, w)[:, 1, :] += p[:h].reshape(-1, 2, w)[:, 0, :]
    return p

def forced(p, u, v):
    lo = (1 << u) - 1
    middle = ((1 << (v-1)) - 1) ^ lo
    hi = ((1 << 22) - 1) ^ (lo | middle)
    r = (ten & lo) | ((ten & middle) << 1) | ((ten & hi) << 2)
    s = r | (1 << u) | (1 << v)
    q = p[s]
    ok = (q != 0) & (q == p[r])
    return int(s[ok.argmax()]) if ok.any() else None

def delete(p, u, v):
    z = p.reshape(-1, 2, 1 << (v-u-1), 2, 1 << u)
    z[:, 1, :, 1, :] -= z[:, 0, :, 0, :]

sat = Solver(name='g4')
top = len(E)
for I in inc:
    f = CardEnc.atmost(I, bound=len(I)-14, top_id=top, encoding=EncType.seqcounter)
    top = f.nv
    sat.append_formula(f.clauses)

def block(core):
    clauses = set()
    for j in range(80):
        perm = list(range(24))
        if j:
            flip = rng.choice((0, 2))
            for i, B in enumerate(blocks):
                permuted = rng.sample(blocks[i ^ flip], len(B))
                for u, v in zip(B, permuted):
                    perm[u] = v
        clauses.add(tuple(sorted(idx[tuple(sorted((perm[u], perm[v])))] for u, v in core)))
    for c in clauses:
        sat.add_clause(list(c))
    return len(clauses)

hist = Counter()
cuts = blocked = tries = 0
for run in range(1, 25):
    if time.monotonic() - start > 225:
        break
    while True:
        if time.monotonic() - start > 235:
            break
        if run == 1:
            G = set(E)
        else:
            sat.set_phases([i if rng.random() < 0.26 else -i for i in range(1, len(E)+1)])
            if not sat.solve():
                print("UNSAT: seed exhausted", flush=True)
                break
            missing = {i for i in sat.get_model() if 1 <= i <= len(E)}
            G = {e for i, e in enumerate(E, 1) if i not in missing}
        tries += 1
        p = counts(G)
        bad = mixed[p[mixed] == 0]
        if len(bad) == 0:
            break
        assert run != 1
        for s in rng.sample(bad.tolist(), min(len(bad), 32)):
            c = [-i for i in missing if s & bits[i-1] == bits[i-1]]
            assert c
            sat.add_clause(c)
            cuts += 1
    else:
        raise AssertionError
    if time.monotonic() - start > 235 or len(bad):
        break
    assert p[X] == p[Y] == 0
    d = [sum(v in e for e in G) for v in range(24)]
    assert min(d) >= 14
    orig = (len(G), min(d), int(p[mixed].min()))
    order = sorted(G)
    rng.shuffle(order)
    W = {}
    while order:
        # Even the degree-biased order eventually tries every edge, with no degree veto.
        j = (max(range(len(order)), key=lambda j: min(d[v] for v in order[j]))
             if run % 2 == 0 else len(order)-1)
        u, v = e = order.pop(j)
        s = forced(p, u, v)
        if s is None:
            delete(p, u, v)
            G.remove(e)
            d[u] -= 1
            d[v] -= 1
        else:
            W[e] = s
    del p
    p = counts(G)
    minimum = int(p[mixed].min())
    assert minimum > 0 and p[X] == p[Y] == 0 and set(W) == G
    for (u, v), s in W.items():
        assert p[ALL ^ s] > 0 and p[s] == p[s ^ (1 << u) ^ (1 << v)] > 0
    hist[min(d)] += 1
    print("run", run, "start(edges,delta,min_mixed_P)", orig, "core_edges", len(G),
          "degree_hist", sorted(Counter(d).items()), "min_mixed_P", minimum,
          "verified_deletions", len(W), flush=True)
    if min(d) >= 14:
        seen = {0}
        for _ in range(24):
            seen |= {v for u, v in G if u in seen} | {u for u, v in G if v in seen}
        assert len(seen) == 24
        print("COUNTEREXAMPLE edges", sorted(G))
        print("witnesses (u,v,S_bitmask,P(S),P(S-complement))",
              [(u, v, s, int(p[s]), int(p[ALL ^ s])) for (u, v), s in sorted(W.items())])
        break
    blocked += block(G)
print("core_delta_hist", sorted(hist.items()), "starts_tested", tries,
      "F_cuts", cuts, "core_image_clauses", blocked, "seconds", round(time.monotonic()-start, 2))
sat.delete()
```
