```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import ceil, comb, factorial, floor, prod

R = 6
SCALE = 10**6

# A bit marks a deleted leaf. Each entry is (representative mask, orbit size).
def combine(child, span, arity):
    out = defaultdict(list)
    for counts in combinations_with_replacement(sorted(child), arity):
        r = sum(counts)
        if r > R:
            continue
        for items in product(*(child[k] for k in counts)):
            masks, weights = zip(*items)
            if any(counts[i] == counts[i+1] and masks[i] > masks[i+1]
                   for i in range(arity-1)):
                continue
            permutations = factorial(arity) // prod(
                factorial(k) for k in Counter(masks).values())
            mask = sum(m << (i * span) for i, m in enumerate(masks))
            out[r].append((mask, permutations * prod(weights)))
    for r in range(min(R, arity * span) + 1):
        assert sum(w for _, w in out[r]) == comb(arity * span, r)
    return out

def distance_product(parent, x):
    # Each edge contributes its descendant-side weight to (Dx) at the root.
    sub = x.copy()
    for v in range(len(x)-1, 0, -1):
        sub[parent[v]] += sub[v]
    total = sub[0]
    y = [sum(sub[1:])] + [0] * (len(x)-1)
    for v in range(1, len(x)):
        y[v] = y[parent[v]] + total - 2*sub[v]
    return y

def bounds(parent, ticks):
    x = [1] * len(parent)
    ans = {}
    for t in range(max(ticks)+1):
        y = distance_product(parent, x)
        if t in ticks:
            lo = hi = 0
            for i in range(1, len(x)):
                if y[i]*x[lo] < y[lo]*x[i]:
                    lo = i
                if y[i]*x[hi] > y[hi]*x[i]:
                    hi = i
            ans[t] = Fraction(y[lo], x[lo]), Fraction(y[hi], x[hi])
        if t == 0:
            wiener = sum(y)//2
        x = y
    return ans, wiener

for h in (5, 6):
    span = 1
    child = {0: [(0, 1)], 1: [(1, 1)]}
    for _ in range(h-1):
        child = combine(child, span, 2)
        span *= 2
    root = combine(child, span, 3)
    leaves = 3*span
    parents = leaves//2
    full_n = 3*2**h - 2
    first = full_n - leaves
    full_parent = [-1, 0, 0, 0] + [(v-2)//2 for v in range(4, full_n)]
    even_bits = sum(1 << i for i in range(0, leaves, 2))

    def tree(mask):
        return full_parent[:first] + [full_parent[first+i] for i in range(leaves)
                                      if not ((mask >> i) & 1)]

    def indices(mask):
        return [i for i in range(leaves) if (mask >> i) & 1]

    for r in (4, 5, 6):
        cmask = ((1 << r)-1) << (leaves-r)
        cp = tree(cmask)
        cb, cw = bounds(cp, set(range(9)) | {20})
        groups = defaultdict(list)
        for mask, weight in root[r]:
            s = ((mask ^ (mask >> 1)) & even_bits).bit_count()
            if s < 2:
                continue
            p = tree(mask)
            assert len(p) == full_n-r
            b, w = bounds(p, {4, 20})
            l, u = b[20]
            groups[s].append((l, u, mask, weight, w-cw, b[4][0]))
            if u < cb[20][0]:
                print("COUNTEREXAMPLE h,r,deleted,t,U(T),L(C):",
                      h, r, indices(mask), 20, u, cb[20][0], flush=True)

        print("h,r,n =", h, r, full_n-r, "C deleted =", indices(cmask),
              "W(C) =", cw, flush=True)
        for s, rows in sorted(groups.items()):
            doubles = (r-s)//2
            labeled = sum(row[3] for row in rows)
            assert labeled == comb(parents, s)*comb(parents-s, doubles)*2**s
            rows.sort(key=lambda row: row[0])
            l, u, mask, _, dw, _ = rows[0]
            lo_gap = l - cb[20][1]
            hi_gap = min(row[1] for row in rows) - cb[20][0]
            unique = all(u < row[0] for row in rows[1:])
            print("  s,classes,labeled =", (s, len(rows), labeled),
                  "min gap enclosing numerators / 10^6 =",
                  (floor(SCALE*lo_gap), ceil(SCALE*hi_gap)),
                  "all L20>U20 =", lo_gap > 0,
                  "all L4>U4 =", min(row[5] for row in rows) > cb[4][1],
                  "unique minimizer certified =", unique,
                  "deleted =", indices(mask), "W penalty =", dw, flush=True)
            if (h,r,s) == (5,4,4) or (h == 6 and s == 2):
                tb, _ = bounds(tree(mask), set(range(9)))
                for t in range(9):
                    if cb[t][1] < tb[t][0]:
                        print("    first separation (t, U_t(C), L_t(T)):",
                              t, str(cb[t][1]), str(tb[t][0]), flush=True)
                        break
```
