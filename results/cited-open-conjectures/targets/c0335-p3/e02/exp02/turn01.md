```python
from fractions import Fraction as F
from itertools import combinations

def walk(p):
    ch = [[] for _ in p]
    for v in range(1, len(p)):
        ch[p[v]].append(v)
    order, depth = [0], [0] * len(p)
    for v in order:
        for w in ch[v]:
            order.append(w)
            depth[w] = depth[v] + 1
    assert len(order) == len(p)
    return ch, order, depth

def subtree_sums(p, order, x):
    s = x.copy()
    for v in reversed(order[1:]):
        s[p[v]] += s[v]
    return s

def distance_product(p, order, x):
    s = subtree_sums(p, order, x)
    z = [sum(s[1:])] + [0] * (len(p) - 1)
    for v in order[1:]:
        z[v] = z[p[v]] + s[0] - 2*s[v]
    return z

def power(p, order, t):
    x = [1] * len(p)
    for _ in range(t):
        x = distance_product(p, order, x)
    z = distance_product(p, order, x)
    ratios = [F(a, b) for a, b in zip(z, x)]
    return min(ratios), max(ratios), x, z

def unrooted_key(p, ch, order):
    n = len(p)
    s = subtree_sums(p, order, [1] * n)
    centroids = [v for v in order if 2*(n-s[v]) <= n
                 and all(2*s[w] <= n for w in ch[v])]
    assert 1 <= len(centroids) <= 2
    def encode(v, prev):
        nxt = [w for w in ch[v] if w != prev]
        if p[v] >= 0 and p[v] != prev:
            nxt.append(p[v])
        return "(" + "".join(sorted(encode(w, v) for w in nxt)) + ")"
    return min(encode(v, -1) for v in centroids)

def micro_interval(lo, hi):
    return (lo * 10**6).__floor__(), (hi * 10**6).__ceil__()

for k in (8, 9, 10, 17, 18, 19):
    addr, level = [""], [""]
    for d in range(3):
        level = [a + str(i) for a in level for i in range(4 if d == 0 else 3)]
        addr.extend(level)
    addr.extend(a + str(i) for a in level[:k] for i in range(3))
    n = len(addr)
    assert n == 53 + 3*k
    index = {a: i for i, a in enumerate(addr)}
    p = [-1] + [index[a[:-1]] for a in addr[1:]]
    ch, order, depth = walk(p)
    levels = sorted(depth)
    ckey = unrooted_key(p, ch, order)
    lc, uc, y, z = power(p, order, 12)
    w = subtree_sums(p, order, y)
    norm = sum(e*e for e in y)
    base = sum(a*b for a, b in zip(y, z))
    reps, best_ray, survivors = {}, {}, {}
    eligible = changed = copies = negative = pruned = equal = 0

    for a, b in combinations(range(1, n), 2):
        if depth[a] == depth[b] or addr[a][0] == addr[b][0]:
            continue
        eligible += 1
        q = p.copy()
        q[a], q[b] = p[b], p[a]
        tc, order_t, depth_t = walk(q)
        if sorted(depth_t) == levels:
            continue
        changed += 1
        key = unrooted_key(q, tc, order_t)
        if key == ckey:
            copies += 1
            continue
        assert all(len(u) == len(v) for u, v in zip(tc, ch))
        h, j = p[a], p[b]
        dw = w[a] - w[b]
        delta = 2*dw*(z[j] - z[h] - (depth[h] + depth[j])*dw)
        st = subtree_sums(q, order_t, y)
        assert base + delta == 2*sum(s*(st[0]-s) for s in st[1:])
        ray = F(base + delta, norm)
        negative += delta < 0
        reps.setdefault(key, (q, order_t))
        best_ray[key] = max(ray, best_ray.get(key, ray))
        if ray >= uc:
            pruned += 1
            equal += ray == uc
        else:
            survivors.setdefault(key, (a, b, q, order_t))

    c_bounds = {12: (lc, uc)}
    def cb(t):
        if t not in c_bounds:
            c_bounds[t] = power(p, order, t)[:2]
        return c_bounds[t]

    outcomes = {}
    for a, b, q, order_t in survivors.values():
        for t in (12, 24, 48, 96):
            l, u = power(q, order_t, t)[:2]
            cl, cu = cb(t)
            if u < cl:
                outcome = ("win", t)
                print("COUNTEREXAMPLE:", k, addr[a], addr[b], "t =", t,
                      "U_t(T) =", u, "< L_t(C) =", cl)
                break
            if l > cu:
                outcome = ("loss", t)
                break
        else:
            outcome = ("unresolved", t)
        outcomes[outcome] = outcomes.get(outcome, 0) + 1

    # Enclose the actual minimum over all nonisomorphic rivals, including
    # pruned ones. Skip a class only if its Rayleigh bound exceeds an incumbent U.
    best_lo = best_hi = None
    for key in sorted(reps, key=best_ray.get):
        if best_hi is not None and best_ray[key] > best_hi:
            break
        lo, hi = power(*reps[key], 32)[:2]
        best_lo = lo if best_lo is None else min(best_lo, lo)
        best_hi = hi if best_hi is None else min(best_hi, hi)
    cl, cu = cb(32)
    print(dict(k=k, n=n, eligible_pairs=eligible, level_changing=changed,
               unrooted_C_copies=copies, rival_classes=len(reps),
               negative_delta_pairs=negative, pruned_pairs=pruned,
               prune_equalities=equal, survivor_pairs=changed-copies-pruned,
               survivor_classes=len(survivors), survivor_results=outcomes,
               C_micro=micro_interval(cl, cu),
               min_rival_micro=micro_interval(best_lo, best_hi),
               min_gap_micro=micro_interval(best_lo-cu, best_hi-cl)), flush=True)
```
