```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from math import prod

# Root at a pentagon Q maximizing its degree sum. A_i includes q_i itself.
# Replacing q_i by any x in A_i gives another pentagon, so d(x) <= d(q_i).
# delta_i = 13-d(q_i); h_i = 13-|A_{i-1}|-|A_{i+1}|.
def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in compositions(n - i, k - 1):
                yield (i,) + tail

def roots():
    for t in range(1, 5):
        for z in range(t + 1):
            ds = t + z - 1
            if ds > 3:
                continue
            for marked in combinations_with_replacement(range(5), t - z):
                b = tuple(marked.count(i) for i in range(5))
                for d in compositions(ds, 5):
                    key = tuple(zip(b, d))
                    if any(tuple(key[(r + s*i) % 5] for i in range(5)) < key
                           for r in range(5) for s in (-1, 1)):
                        continue
                    h = [b[i] + d[i] for i in range(5)]
                    a = tuple(7-t+h[(i+2)%5]+h[(i+3)%5] for i in range(5))
                    assert sum(a) == 33-t
                    assert all(a[i-1]+a[(i+1)%5]+h[i] == 13 for i in range(5))
                    room = 9 - sum(x*y for x,y in zip(a,d))
                    if room >= 0:
                        yield (-1,)*z + marked, b,d,h,a,room

def exceptional_graphs(q):
    t = len(q)
    pairs = list(combinations(range(t),2))
    perms = [p for p in permutations(range(t)) if all(q[p[i]] == q[i] for i in range(t))]
    for bits in range(1 << len(pairs)):
        edges = {p for j,p in enumerate(pairs) if bits >> j & 1}
        if any(q[e] == q[f] != -1 for e,f in edges):
            continue
        if any(sum(1 << j for j,(e,f) in enumerate(pairs)
                   if tuple(sorted((p[e],p[f]))) in edges) < bits for p in perms):
            continue
        F = [0]*t
        for e,f in edges:
            F[e] |= 1 << f
            F[f] |= 1 << e
        if all(not (F[e] & F[f]) for e,f in edges):
            yield F,len(edges)

def signatures(q,b,d,h,a,room,F,ef):
    t = len(q)
    B = [sum(1 << e for e in range(t) if q[e] == i) for i in range(5)]
    K = []
    for i in range(5):
        masks = []
        for u in range(1 << t):
            if u & (B[i-1] | B[(i+1)%5]):
                continue
            if any(u >> e & 1 and F[e] & u for e in range(t)):
                continue
            # A missed neighbour of q_i has no neighbours in A_{i-1}, A_{i+1}.
            # Maximality therefore demands a common exceptional neighbour.
            if any((B[i] & ~u) >> e & 1 and not (F[e] & u) for e in range(t)):
                continue
            masks.append(u)
        assert B[i] in masks
        K.append(masks)
    for e,f in combinations(range(t),2):
        pair = (1 << e) | (1 << f)
        if not (F[e] >> f & 1 or F[e] & F[f] or
                any(u & pair == pair for masks in K for u in masks)):
            return
    base = sum(a[i-1]*a[i] for i in range(5))
    maxlost = base + 13*t - ef - 210
    opts = []
    for e in range(t):
        bit = 1 << e
        ranges = []
        with_e,without_e = [],[]
        for i in range(5):
            yes = [u for u in K[i] if u & bit]
            no = [u for u in K[i] if not u & bit]
            with_e.append(max((u.bit_count() for u in yes),default=-1))
            without_e.append(max((u.bit_count() for u in no),default=-1))
            pinned = int(q[e] == i)
            lo = pinned + (a[i]-1)*int(not no)
            hi = pinned + (a[i]-1)*int(bool(yes))
            ranges.append(range(lo,hi+1))
        choices = []
        for n in product(*ranges):
            de = 13 - F[e].bit_count() - sum(n)
            if not 0 <= de <= room:
                continue
            lost = sum(n[i-1]*n[i] for i in range(5))
            if lost > maxlost - de:
                continue
            if any(a[(i+3)%5]+n[i]+n[(i+1)%5] > 13 for i in range(5)):
                continue
            extra = de
            for i in range(5):
                side = n[i-1] + n[(i+1)%5]
                if a[i-1]+a[(i+1)%5]-side+1 > 13:
                    break
                if q[e] != i and not side and not (B[i] & F[e]):
                    break
                if n[i] < a[i] and not side and not any(
                        not (u & bit) and u & F[e] for u in K[i]):
                    break
                extra += n[i]*max(0,b[i]+side-with_e[i])
                extra += (a[i]-n[i])*max(0,b[i]-without_e[i])
                if extra > room:
                    break
            else:
                choices.append(n)
        if not choices:
            return
        opts.append(choices)
    return opts

stats = {}
heavy = []
for q,b,d,h,a,room in roots():
    t,z = len(q),q.count(-1)
    c = stats.setdefault((t,z),Counter())
    c['roots'] += 1
    for F,ef in exceptional_graphs(q):
        c['exceptional_graphs'] += 1
        opts = signatures(q,b,d,h,a,room,F,ef)
        if opts is not None:
            lengths = tuple(map(len,opts))
            work = prod(lengths)
            c['live_skeletons'] += 1
            c['profile_products'] += work
            c['largest_product'] = max(c['largest_product'],work)
            heavy.append((work,q,d,a,tuple(F),lengths))
for key,c in sorted(stats.items()):
    print("exceptions,unmarked",key,dict(c))
print("Largest surviving profile products (not yet hosts):")
for row in sorted(heavy,reverse=True)[:6]:
    print(row)
```
