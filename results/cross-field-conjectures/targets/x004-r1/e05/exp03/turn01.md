```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from random import Random

M = 12
ID = tuple(range(1, M + 1))
KS = (3, 6, 9)
FULL = (1 << M) - 1
BIT = (0,) + tuple(1 << j for j in range(M))

# Every finite breakpoint is a multiple of 1/60: slopes differ by at most 6.
# Even codes represent endpoints (120*t); an odd code represents the open
# cell between its two neighboring even codes. INF denotes no upper bound.
INF = 10**9
DOMAIN = (-119, INF)  # t > -1
def singleton(I):
    return I[0] == I[1] and I[0] % 2 == 0

def representative(I):
    l, h = I
    if l <= 0 <= h:
        return Fraction(0)
    z = -((-l) // 120)
    if 120*z <= h:
        return Fraction(z)
    return Fraction(l + h, 240)

def swap(r, c):
    return r[:c-1] + (r[c], r[c-1]) + r[c+1:]

rng = Random(316)
orders = []
while len(orders) < 256:
    p = list(ID)
    rng.shuffle(p)
    p = tuple(p)
    if sum(a < b for a, b in zip(p, p[1:])) >= 2 and p not in orders:
        orders.append(p)

total = Counter()
by_k = {ks: Counter() for ks in product(KS, repeat=2)}
point_hist = Counter()
point_orders = set()
tie_orders = set()
examples = {}

def save(kind, truth, ks, path, box, detail):
    if kind not in examples or len(path) < len(examples[kind][2]):
        examples[kind] = (truth, ks, tuple(path), box, detail)

class FoundCycle(Exception):
    pass

def search(truth):
    ranks = (ID, truth)
    root = ranks
    weights = [{g: 11-j for j, g in enumerate(r)} for r in ranks]
    tops = [{k: sum(BIT[g] for g in r[:k]) for k in KS} for r in ranks]

    @cache
    def allocation(s):
        a, b = s
        u = v = used = own = 0
        for _ in range(6):
            while used & BIT[a[u]]:
                u += 1
            g = BIT[a[u]]
            used |= g
            own |= g
            u += 1
            while used & BIT[b[v]]:
                v += 1
            used |= BIT[b[v]]
            v += 1
        return own

    @cache
    def base(i, mask):
        return sum(weights[i][g] for g in ID if mask & BIT[g])

    @cache
    def options(s, i):
        out = []
        for c in range(M):
            r = swap(s[i], c) if c else s[i]
            q = (s[0], r) if i else (r, s[1])
            mask = allocation(q) ^ (FULL if i else 0)
            out.append((q, mask, base(i, mask)))
        return tuple(out)

    @cache
    def local(s, i, k):
        opts = options(s, i)
        forms = tuple((a, (mask & tops[i][k]).bit_count()) for _, mask, a in opts)
        edges = []
        for c in range(1, M):
            a, b = forms[c]
            if forms[c] == forms[0]:
                continue
            l, h = DOMAIN
            for A, B in set(forms):
                da, db = a-A, b-B
                strict = (A, B) == forms[0]
                if not db:
                    if da < 0 or (strict and da == 0):
                        l, h = 1, 0
                        break
                else:
                    assert 120 % abs(db) == 0 and abs(db) <= 6
                    x = (-120*da) // db
                    if db > 0:
                        l = max(l, x + strict)
                    else:
                        h = min(h, x - strict)
                if l > h:
                    break
            if l <= h:
                edges.append((c, opts[c][0], l, h))
        ties = []
        for (c, _, l, h), (d, _, L, H) in combinations(edges, 2):
            x, y = max(l, L), min(h, H)
            if x <= y and forms[c] != forms[d]:
                assert opts[c][1] != opts[d][1] and singleton((x, y))
                ties.append((x, c, d))
        return edges, ties

    for ks in product(KS, repeat=2):
        st = Counter()
        path = []
        active = {}

        def dfs(s, box):
            depth = len(path)
            st["prefixes"] += 1
            st["max_depth"] = max(st["max_depth"], depth)
            active[s] = depth
            extended = had_tie = False
            for i in (0, 1):
                old = box[i]
                edges, ties = local(s, i, ks[i])
                for x, c, d in ties:
                    if old[0] <= x <= old[1]:
                        had_tie = True
                        if "tie" not in examples or depth+1 < len(examples["tie"][2]):
                            B = list(box)
                            B[i] = (x, x)
                            save("tie", truth, ks, path+[(i+1, c)], tuple(B), (i+1, c, d))
                for c, q, l, h in edges:
                    J = max(old[0], l), min(old[1], h)
                    if J[0] > J[1]:
                        continue
                    extended = True
                    B = (box[0], J) if i else (J, box[1])
                    path.append((i+1, c))
                    if singleton(J) and not singleton(old):
                        st["new_singletons"] += 1
                        point_hist[(i+1, Fraction(J[0], 120))] += 1
                        save("forced", truth, ks, path, B, i+1)
                    if q in active:
                        save("cycle", truth, ks, path, B, active[q])
                        raise FoundCycle
                    dfs(q, B)
                    path.pop()
            st["tie_prefixes"] += int(had_tie)
            st["no_extension"] += int(not extended)
            del active[s]

        dfs(root, (DOMAIN, DOMAIN))
        st["cases"] = 1
        st["tie_cases"] = int(st["tie_prefixes"] > 0)
        st["forced_cases"] = int(st["new_singletons"] > 0)
        if st["tie_cases"]:
            tie_orders.add(truth)
        if st["forced_cases"]:
            point_orders.add(truth)
        maximum = st.pop("max_depth")
        for counter in (total, by_k[ks]):
            counter.update(st)
            counter["max_depth"] = max(counter["max_depth"], maximum)
    for f in (local, options, allocation, base):
        f.cache_clear()

# Independent replay using item sets, true-rank utilities and all 12 bids.
def replay(kind):
    truth, ks, path, box, detail = examples[kind]
    ts = tuple(map(representative, box))
    ranks = (ID, truth)
    s = ranks
    seen = [s]
    binds = [set(), set()]
    print("WITNESS", kind, "truth2", truth, "k", ks, "t", tuple(map(str, ts)),
          "moves", path, "detail", detail)
    for step, (mover, cut) in enumerate(path, 1):
        i = mover-1
        bundles, forms, scores = [], [], []
        for c in range(M):
            q = list(s)
            if c:
                q[i] = swap(q[i], c)
            available = set(ID)
            own = []
            for j in range(M):
                g = next(g for g in q[j % 2] if g in available)
                available.remove(g)
                if j % 2 == i:
                    own.append(g)
            js = [ranks[i].index(g)+1 for g in own]
            a, b = sum(M-j for j in js), sum(j <= ks[i] for j in js)
            bundles.append(tuple(sorted(own)))
            forms.append((a, b))
            scores.append(a + b*ts[i])
        assert scores[cut] == max(scores) and scores[cut] > scores[0]
        tight = []
        for d in range(1, M):
            if scores[d] == scores[cut] and forms[d] != forms[cut]:
                sign = ">=" if forms[cut][1] > forms[d][1] else "<="
                assert bundles[d] != bundles[cut]
                binds[i].add(sign)
                tight.append((d, forms[d], bundles[d], sign))
        print(" step", step, "mover/cut", (mover, cut), "payoffs[stay,1..11]",
              ",".join(map(str, scores)), "chosen(form,bundle)", (forms[cut], bundles[cut]),
              "binding(other_cut,form,bundle,bound_on_t)", tight)
        q = list(s)
        q[i] = swap(q[i], cut)
        s = tuple(q)
        seen.append(s)
    if kind == "forced":
        assert binds[detail-1] == {"<=", ">="}
    if kind == "cycle":
        assert seen[-1] == seen[detail]
        print("REPEATED full reports at steps", detail, len(path), seen[-1])

try:
    for index, truth in enumerate(orders, 1):
        search(truth)
        if index % 64 == 0:
            print("completed orders", index, "prefixes", total["prefixes"], flush=True)
except FoundCycle:
    replay("cycle")
else:
    print("NO CYCLE; totals", dict(total), "edges", total["prefixes"]-total["cases"])
    print("orders with breakpoint ties", len(tie_orders),
          "orders with forced singletons", len(point_orders))
    print("first singleton events by (agent,t)",
          sorted((i, str(t), n) for (i,t), n in point_hist.items()))
    for ks, st in by_k.items():
        print("k", ks, dict(st))
    if "forced" in examples:
        replay("forced")
    elif "tie" in examples:
        replay("tie")
```
