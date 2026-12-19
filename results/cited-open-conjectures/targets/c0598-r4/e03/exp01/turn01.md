```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def components(a, s):
    while s:
        q = s & -s
        c = q
        while q:
            f = 0
            for i in bits(q):
                f |= a[i]
            q = f & s & ~c
            c |= q
        yield c
        s &= ~c

def induced(a, s):
    vs = list(bits(s))
    return [sum(1 << j for j, y in enumerate(vs) if a[x] >> y & 1) for x in vs]

# Ordered cop coordinates make simultaneous moves a sequence of independent
# bitwise intersections. The bits in each array entry are robber vertices.
def game(a, k):
    n = len(a)
    F = (1 << n) - 1
    N = [s | (1 << i) for i, s in enumerate(a)]
    choices = [list(bits(s)) for s in N]
    W = np.full((n,) * k, F, dtype=np.uint32)
    for axis in range(k):
        dims = [1] * k
        dims[axis] = n
        W &= np.array([F ^ s for s in N], dtype=np.uint32).reshape(dims)
    while np.all(W):
        E = np.zeros_like(W)
        for i, s in enumerate(N):
            E |= ((W & np.uint32(s)) != 0).astype(np.uint32) << np.uint32(i)
        for axis in range(k):
            T = np.moveaxis(E, axis, 0)
            E = np.moveaxis(np.stack([np.bitwise_and.reduce(T[js], axis=0)
                                      for js in choices]), 0, axis)
        Z = W & E
        if np.array_equal(Z, W):
            return W
        W = Z
    return None

def dismantles(a, s):
    while s & (s - 1):
        for i in bits(s):
            ni = (a[i] | (1 << i)) & s
            if any(not (ni & ~(a[j] | (1 << j))) for j in bits(ni ^ (1 << i))):
                s ^= 1 << i
                break
        else:
            return False
    return True

def guards_win(a, anti, k):
    for c in components(a, anti):
        if dismantles(a, c):
            continue
        if k == 1:
            return False
        ns = [(a[i] | (1 << i)) & c for i in bits(c)]
        if any((x | y) == c for x, y in combinations_with_replacement(ns, 2)):
            continue
        if game(induced(a, c), 2) is not None:
            return False
    return True

def paths(a, length, cycle=False):
    F = (1 << len(a)) - 1
    def rec(p, avail):
        x = p[-1]
        if len(p) == length - int(cycle):
            if not cycle:
                if p[0] < x:
                    yield p
            else:
                end = a[x] & a[p[0]] & ~((1 << (p[1] + 1)) - 1)
                for y in p[1:-1]:
                    end &= ~a[y]
                for y in p:
                    end &= ~(1 << y)
                for y in bits(end):
                    yield p + (y,)
            return
        nxt = avail & a[x]
        rest = avail & ~a[x] & ~(1 << x)
        for y in bits(nxt):
            yield from rec(p + (y,), rest)
    for i in range(len(a)):
        yield from rec((i,), (F & ~((1 << (i + 1)) - 1)) if cycle else F)

def search(t, seconds):
    n = t + 22
    F = (1 << n) - 1
    H = list(range(2, 2 + t))
    pairs = list(combinations(range(n), 2))
    eid = {p: i for i, p in enumerate(pairs, 1)}
    def e(i, j):
        return eid[min(i, j), max(i, j)]
    cnt = Counter()
    end = monotonic() + seconds
    with Minisat22() as sat:
        sat.add_clause([len(pairs), -len(pairs)])
        for i, j in pairs:
            val = None
            if i < 2 and j >= 2:
                p = j - (2 + t)
                val = p >= 0 and (p >= 16 or (p < 8) == (i == 0))
            elif i in H and j in H:
                val = (j - i) in (1, t - 1)
            if val is not None:
                sat.add_clause([e(i, j) if val else -e(i, j)])
        # Everything outside H is already connected via the common neighbors.
        sat.add_clause([e(i, j) for i in H for j in range(2 + t, n)])
        sat.set_phases(list(range(1, len(pairs) + 1)))
        while monotonic() < end:
            sat.conf_budget(1800)
            ok = sat.solve_limited()
            if ok is None:
                cnt["conflict_budget_interrupts"] += 1
                continue
            if not ok:
                cnt["exhausted"] = 1
                break
            cnt["SAT_models"] += 1
            pos = set(v for v in sat.get_model() if v > 0)
            a = [0] * n
            for idx, (i, j) in enumerate(pairs, 1):
                if idx in pos:
                    a[i] |= 1 << j
                    a[j] |= 1 << i
            N = [s | (1 << i) for i, s in enumerate(a)]
            def block(ids):
                sat.add_clause([-z if z in pos else z for z in ids])
            def block_guard(g, anti):
                ids = {e(x, y) for x in g for y in range(n) if x != y}
                ids.update(e(x, y) for x, y in combinations(bits(anti), 2))
                block(sorted(ids))
            num = 0
            for p in paths(a, 6):
                block(e(x, y) for x, y in combinations(p, 2))
                num += 1
                if num == 64:
                    break
            if num:
                cnt["P6_clauses"] += num
                cnt["models_with_P6"] += 1
                continue
            assert list(components(a, F)) == [F]
            cnt["connected_P6_free"] += 1
            for p in paths(a, 6, True):
                covered = 0
                for x in p:
                    covered |= N[x]
                if covered != F:
                    continue
                ids = {e(x, y) for x, y in combinations(p, 2)}
                for y in range(n):
                    if y not in p:
                        ids.add(e(y, next(x for x in p if a[y] >> x & 1)))
                block(sorted(ids))
                cnt["skipped_dominating_C6"] += 1
                break
            else:
                # Learn both distinguished singleton obstructions if present.
                passes = []
                for x in (0, 1):
                    anti = F ^ N[x]
                    passes.append(not guards_win(a, anti, 2))
                    if not passes[-1]:
                        block_guard((x,), anti)
                    else:
                        cnt["passes_" + ("u", "v")[x]] += 1
                # A dominating triple gives a shorter, independently valid cut.
                for g in combinations(sorted(range(n), key=lambda x: -N[x].bit_count()), 3):
                    if (N[g[0]] | N[g[1]] | N[g[2]]) == F:
                        block(e(y, next(x for x in g if a[y] >> x & 1))
                              for y in range(n) if y not in g)
                        cnt["dominating_triple"] += 1
                        break
                if not all(passes):
                    continue
                cnt["passes_both_u_v"] += 1
                for x in range(2, n):
                    anti = F ^ N[x]
                    if guards_win(a, anti, 2):
                        block_guard((x,), anti)
                        break
                else:
                    cnt["passes_all_singletons"] += 1
                    for x, y in pairs:
                        anti = F & ~(N[x] | N[y])
                        if guards_win(a, anti, 1):
                            block_guard((x, y), anti)
                            break
                    else:
                        cnt["passes_all_singletons_and_pairs"] += 1
                        W = game(a, 3)
                        if W is not None:
                            # Independent certificate check, on cop multisets.
                            from itertools import product
                            cert = {C: int(W[C]) for C in
                                    combinations_with_replacement(range(n), 3)}
                            for C, w in cert.items():
                                assert w and not w & (N[C[0]] | N[C[1]] | N[C[2]])
                                for D in product(*(bits(N[x]) for x in C)):
                                    d = cert[tuple(sorted(D))]
                                    assert all(N[r] & d for r in bits(w))
                            print("COUNTEREXAMPLE", t, "adjacency rows", a,
                                  "W in lexicographic multiset order", list(cert.values()),
                                  flush=True)
                            return
                        cnt["three_mobile_cops_win"] += 1
                        block(range(1, len(pairs) + 1))
    print("C" + str(t), dict(sorted(cnt.items())),
          "both-filter survivors:", cnt["passes_all_singletons_and_pairs"], flush=True)

P = list(combinations(range(5), 2))
pet = [sum(1 << j for j, y in enumerate(P) if set(x).isdisjoint(y)) for x in P]
assert next(paths(pet, 6), None) is None
assert game(pet, 2) is not None and game(pet, 3) is None
print("Petersen checkpoint passed", flush=True)
for t in (4, 5):
    search(t, 103)
```
