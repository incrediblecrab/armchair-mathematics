```python
from collections import Counter
from itertools import combinations, permutations
from random import Random

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t

def reach(rows, root, live):
    seen = todo = 1 << root
    while todo and seen != live:
        t = todo & -todo
        new = rows[t.bit_length()-1] & live & ~seen
        todo = (todo ^ t) | new
        seen |= new
    return seen

def deletion_checks(a, b, live):
    vs = tuple(bits(live))
    for k in range(3):
        for deleted in combinations(vs, k):
            s = sum(1 << x for x in deleted)
            left = live ^ s
            root = (left & -left).bit_length() - 1
            yield s, left, reach(a, root, left), reach(b, root, left)

def strong3(a, b, live):
    return live.bit_count() >= 4 and all(
        left == f == r for _, left, f, r in deletion_checks(a, b, live)
    )

def path_interior(a, b, live, u, v):
    levels = [1 << u]
    seen = levels[0]
    while not levels[-1] & (1 << v):
        nxt = 0
        for x in bits(levels[-1]):
            nxt |= a[x]
        nxt &= live & ~seen
        if not nxt:
            return None
        seen |= nxt
        levels.append(nxt)
    interior = 0
    x = v
    for level in reversed(levels[1:-1]):
        choices = b[x] & level
        t = choices & -choices
        assert t
        interior |= t
        x = t.bit_length() - 1
    return interior

def missing_arc_cut(a, b, live, u, v):
    # u->v is absent. Find S of size <=2 hitting every replacement path.
    if a[u].bit_count() <= 2:
        return a[u]
    if b[v].bit_count() <= 2:
        return b[v]
    mandatory = a[u] & b[v]
    if mandatory.bit_count() > 2:
        return None

    def search(s):
        p = path_interior(a, b, live ^ s, u, v)
        if p is None:
            return s
        assert p
        if s.bit_count() == 2:
            return None
        # Any separator extending s must hit this particular surviving path.
        for x in bits(p):
            ans = search(s | (1 << x))
            if ans is not None:
                return ans
        return None

    return search(mandatory)

def make_parent(n, seed):
    live = (1 << n) - 1
    a = [live ^ (1 << u) for u in range(n)]
    b = a.copy()
    order = [(u, v) for u in range(n) for v in range(n) if u != v]
    rng = Random(seed)
    for protect in (True, False):
        rng.shuffle(order)
        for u, v in order:
            U, V = 1 << u, 1 << v
            if not a[u] & V:
                continue
            if (a[u].bit_count() <= 3 + int(protect and u % 2 == 0) or
                b[v].bit_count() <= 3 + int(protect and v % 2 == 1)):
                continue
            a[u] ^= V
            b[v] ^= U
            if missing_arc_cut(a, b, live, u, v) is not None:
                a[u] |= V
                b[v] |= U
    return a, b

def classify(a, b, live, parent_cuts):
    cert, removable = {}, []
    for u in bits(live):
        for v in bits(a[u]):
            U, V = 1 << u, 1 << v
            a[u] ^= V
            b[v] ^= U
            s = parent_cuts.get((u, v))
            if s is None or s & ~live:
                s = missing_arc_cut(a, b, live, u, v)
            if s is None:
                removable.append((u, v))
            else:
                assert s.bit_count() == 2 and not s & (U | V)
                r = reach(a, u, live ^ s)
                assert not r & V
                cert[u, v] = (s, r)
            a[u] |= V
            b[v] |= U
    return cert, removable

def split_leaves(a, b, live, xs, history=()):
    if not xs:
        yield a, b, live, history
        return
    x = xs[0]
    P, Q = tuple(bits(b[x])), tuple(bits(a[x]))
    assert len(P) == len(Q) == 3
    for targets in permutations(Q):
        pairs = tuple(zip(P, targets))
        if any(p == q or a[p] & (1 << q) for p, q in pairs):
            continue
        aa = [row & ~(1 << x) for row in a]
        bb = [row & ~(1 << x) for row in b]
        aa[x] = bb[x] = 0
        for p, q in pairs:
            aa[p] |= 1 << q
            bb[q] |= 1 << p
        yield from split_leaves(aa, bb, live ^ (1 << x), xs[1:],
                                history + ((x, pairs),))

def sweep(n):
    live = (1 << n) - 1
    doubles, scores, counts = Counter(), Counter(), Counter()
    best = None
    best_example = None
    for i in range(64):
        seed = 1000*n + i
        a, b = make_parent(n, seed)
        assert strong3(a, b, live)
        parent_cert, rem = classify(a, b, live, {})
        assert not rem
        xs = tuple(u for u in range(n) if a[u].bit_count() == b[u].bit_count() == 3)
        doubles[len(xs)] += 1
        if not 1 <= len(xs) <= 4:
            continue
        counts["eligible_parents"] += 1
        pc = {e: s for e, (s, r) in parent_cert.items()}
        legal = strong = 0
        for aa, bb, left, history in split_leaves(a, b, live, xs):
            legal += 1
            assert all((aa[u].bit_count(), bb[u].bit_count()) ==
                       (a[u].bit_count(), b[u].bit_count()) for u in bits(left))
            if not strong3(aa, bb, left):
                continue
            strong += 1
            cert, removable = classify(aa, bb, left, pc)
            bypass = tuple(e for e in removable if e not in pc)
            inherited = tuple(e for e in removable if e in pc)
            scores[len(bypass), len(inherited)] += 1
            if best is None or len(removable) < best:
                best = len(removable)
                checks = list(deletion_checks(aa, bb, left))
                best_example = dict(
                    seed=seed, parent_rows=a.copy(), splits=history,
                    live_mask=left, final_rows=aa.copy(),
                    degrees_u_in_out=[(u, bb[u].bit_count(), aa[u].bit_count())
                                      for u in bits(left)],
                    checks_passed_by_size=tuple(sum(s.bit_count() == k and l == f == r
                                                    for s,l,f,r in checks) for k in range(3)),
                    removable_bypasses=bypass, removable_inherited=inherited
                )
                if best == 0:
                    best_example["checks_S_live_forward_reverse"] = checks
                    best_example["cert_u_v_S_R"] = [(u,v,s,r) for (u,v),(s,r) in cert.items()]
        counts["legal_leaves"] += legal
        counts["strong_leaves"] += strong
        counts["parents_with_legal_leaf"] += int(legal > 0)
        counts["parents_with_strong_leaf"] += int(strong > 0)
    print("order", n, "parent_(3,3)_hist", sorted(doubles.items()),
          "counts", dict(counts), "min_removable", best, flush=True)
    print("removable_(bypass,inherited):multiplicity", sorted(scores.items()), flush=True)
    print("first_minimizer", best_example, flush=True)

for n in (16, 17):
    sweep(n)
```
