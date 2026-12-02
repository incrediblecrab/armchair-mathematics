```python
from fractions import Fraction as Q
from itertools import product
from math import floor, ceil

def rooted(p):
    ch = [[] for _ in p]
    for v in range(1, len(p)):
        ch[p[v]].append(v)
    order, depth = [0], [0] * len(p)
    for v in order:
        for w in ch[v]:
            depth[w] = depth[v] + 1
            order.append(w)
    assert len(order) == len(p)
    return ch, order[1:], depth

def masses(p, order, x):
    s = x.copy()
    for v in reversed(order):
        s[p[v]] += s[v]
    return s

def Dmul(p, order, x):
    s = masses(p, order, x)
    M = s[0]
    y = [0] * len(p)
    y[0] = sum(s) - M
    for v in order:
        y[v] = y[p[v]] + M - 2*s[v]
    return y

def power(p, order, k):
    x = [1] * len(p)
    for _ in range(k):
        x = Dmul(p, order, x)
    return x, Dmul(p, order, x)

def bounds(x, y):
    a = b = 0
    for v in range(1, len(x)):
        if y[v]*x[a] < y[a]*x[v]:
            a = v
        if y[v]*x[b] > y[b]*x[v]:
            b = v
    return Q(y[a], x[a]), Q(y[b], x[b])

def dot(a, b):
    return sum(u*v for u, v in zip(a, b))

def free_code(p, ch):
    adj = [list(c) for c in ch]
    for v in range(1, len(p)):
        adj[v].append(p[v])
    degree = list(map(len, adj))
    leaves = [v for v, d in enumerate(degree) if d == 1]
    left = len(p)
    while left > 2:
        left -= len(leaves)
        nxt = []
        for v in leaves:
            for w in adj[v]:
                degree[w] -= 1
                if degree[w] == 1:
                    nxt.append(w)
        leaves = nxt
    def code(v, par):
        return "(" + "".join(sorted(code(w, v) for w in adj[v] if w != par)) + ")"
    return min(code(v, -1) for v in leaves)

def experiment(h, r):
    n = 4*(1 << h) - 2 + r
    p = [-1] + [max(0, (v-2)//2) for v in range(1, n)]
    ch, order, d = rooted(p)
    branch, typ, orb = ([0]*n for _ in range(3))
    profiles = [None]*n
    types, orbits, reps, seen = {}, {}, {}, set()
    for v in reversed([0] + order):
        key = tuple(sorted(typ[w] for w in ch[v]))
        typ[v] = types.setdefault(key, len(types)+1)
        cs = [profiles[w] for w in ch[v]]
        profiles[v] = (1,) + tuple(
            sum(a[i] for a in cs if i < len(a))
            for i in range(max(map(len, cs), default=0)))
    for v in order:
        branch[v] = v if p[v] == 0 else branch[p[v]]
        key = (orb[p[v]], typ[v])
        orb[v] = orbits.setdefault(key, len(orbits)+1)
        cell = branch[v], d[v], orb[v]
        if cell not in seen:
            seen.add(cell)
            reps.setdefault(cell[:2], []).append(v)

    x, y = power(p, order, 6)
    _, u6 = bounds(x, y)
    base, norm = dot(x, y), dot(x, x)
    s = masses(p, order, x)
    M = s[0]
    path = [0]*n
    for v in order:
        path[v] = path[p[v]] + s[v]

    raw = negative = strict6 = 0
    moves = []
    for j in range(2, h-1):
        for ds in product((j, j+1), repeat=3):
            if min(ds) == max(ds):
                continue
            for roots in product(*(reps[i+1, ds[i]] for i in range(3))):
                for step in (1, -1):
                    raw += 1
                    # Subtree i goes to the old parent of subtree i+step.
                    a, b = [roots[i] for i in range(3) if ds[i] != ds[(i+step)%3]]
                    if profiles[a] == profiles[b]:
                        continue
                    gain = 0
                    for i, v in enumerate(roots):
                        delta = s[roots[(i-step)%3]] - s[v]
                        w = p[v]
                        gain += 2*delta*(d[w]*(M-delta) - 2*path[w])
                    score = base + gain
                    screened = score*u6.denominator > norm*u6.numerator
                    negative += gain < 0
                    strict6 += screened
                    moves.append((score, roots, step, screened))

    cb = {32: bounds(*power(p, order, 32))}
    cc = None
    positive = reverse = equal = unresolved = 0
    bestlo = besthi = witness = None
    for score, roots, step, screened in sorted(moves):
        if screened and besthi is not None and Q(score, norm)-cb[32][1] > besthi:
            positive += 1
            continue
        pt = p.copy()
        for i, v in enumerate(roots):
            pt[v] = p[roots[(i+step)%3]]
        ct, ot, dt = rooted(pt)
        assert all(len(a) == len(b) for a, b in zip(ct, ch))
        assert sorted(dt) != sorted(d)
        assert dot(x, Dmul(pt, ot, x)) == score
        iso = False
        for k in (32, 64, 96):
            if k not in cb:
                cb[k] = bounds(*power(p, order, k))
            lc, uc = cb[k]
            lt, ut = bounds(*power(pt, ot, k))
            lo = max(lt, Q(score, norm)) - uc
            hi = ut - lc
            if lo > 0 or hi < 0:
                break
            if k == 32:
                if cc is None:
                    cc = free_code(p, ch)
                if free_code(pt, ct) == cc:
                    iso = True
                    lo = hi = Q(0)
                    break
        if lo > 0:
            positive += 1
        elif hi < 0:
            if reverse == 0:
                print("REVERSAL h,r,n,roots,step,k,U(T),L(C):",
                      h, r, n, roots, step, k, ut, lc)
            reverse += 1
        elif iso:
            equal += 1
        else:
            unresolved += 1
            print("UNRESOLVED:", h, r, roots, step)
        if bestlo is None or lo < bestlo:
            bestlo = lo
        if besthi is None or hi < besthi:
            besthi = hi
            witness = (roots, step, (floor(10**6*lc), ceil(10**6*uc)),
                       (floor(10**6*lt), ceil(10**6*ut)))

    assert positive + reverse + equal + unresolved == len(moves)
    print((h,r,n), (raw,len(moves),negative,strict6),
          (positive,reverse,equal,unresolved),
          (floor(10**6*bestlo),floor(10**6*besthi)), witness, flush=True)
    return raw, len(moves), negative, strict6, positive, reverse, equal, unresolved

print("(h,r,n) (raw,changed_hist,negative_trial_change,strict_screen6)"
      " (T_larger,T_smaller,isomorphic,open) (floors_of_1e6_min_gap_bounds)"
      " (witness_roots,step,1e6_C_bracket,1e6_T_bracket)")
rows = []
for h in range(4, 9):
    for r in sorted({2, 2*((1 << (h-1))//3), 1 << (h-1), (1 << h)-2}):
        rows.append(experiment(h, r))
print("TOTAL:", tuple(map(sum, zip(*rows))))
```
