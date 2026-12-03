```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product

# Coordinates are rho(w alpha_s), with rho(alpha_s)=1. Their signs
# detect right descents; the regular dominant rho has trivial stabilizer.
E = (1, 1, 1)

def step(v, s):
    p, q, r = v
    if s == "a": return -p, q + p, r + 2*p
    if s == "b": return p + q, -q, r + q
    return p + 2*r, q + r, -r

@cache
def value(word):
    return step(value(word[:-1]), word[-1]) if word else E

@cache
def reduced(v):
    if v == E: return ""
    s = next(s for s, n in zip("abc", v) if n < 0)
    return reduced(step(v, s)) + s

@cache
def down(y):
    d = tuple(reduced(value(y[:i] + y[i+1:])) for i in range(len(y)))
    assert len(set(d)) == len(y)
    assert all(len(t) < len(y) and (len(y)-len(t)) % 2 for t in d)
    return d

def edge_test(x, y):
    if len(y) <= len(x) or (len(y)-len(x)) % 2 == 0: return False
    h = y + x[::-1]
    return value(h + h) == E

def show(word):
    return word or "e"

totals = Counter()
by_depth = defaultdict(Counter)
rows = {}
examples = {}

def run(i, j, k):
    raw = "ac"*i + "b" + "ca"*j + "b" + "ac"*k
    w = reduced(value(raw))
    L = len(w)
    B = min(7, L)
    levels = [set() for _ in range(B+1)]
    levels[0].add(w)
    up = defaultdict(list)
    for c, layer in enumerate(levels):
        if c == B: break
        for y in layer:
            for x in down(y):
                h = L - len(x)
                if h <= B:
                    levels[h].add(x)
                    up[x].append(y)

    vertices = set.union(*levels)
    q = {x: len(up[x]) - (L-len(x)) for x in vertices}
    assert min(q.values()) == 0 and q[w] == 0
    covers = {x: [y for y in up[x] if len(y) == len(x)+1] for x in vertices}
    reachable = {}
    counts = Counter()

    def save(kind, x, z, mids=()):
        score = (L, len([v for v in up[x] if q[v]]), L-len(x), i,j,k,x,z)
        if kind in examples and examples[kind][0] <= score: return
        star = {v for v in vertices if edge_test(x, v)}
        assert star == set(up[x])
        # Independently recompute degrees at the certificate vertices.
        for t in star | {x,z}:
            assert len(t) + sum(edge_test(t,v) for v in vertices) == L + q[t]
        examples[kind] = (score, {
            "ijk": (i,j,k), "w": w, "length_w": L, "x": show(x), "d(x)": L+q[x],
            "z": show(z), "d(z)": L+q[z], "middles": sorted(map(show,mids)),
            "full_upward_star_(word,degree)": sorted((show(v), L+q[v]) for v in star)
        })

    for c, layer in enumerate(levels):
        row = Counter()
        for x in sorted(layer):
            row["vertices"] += 1
            ids = {x} if q[x] else set()
            for y in covers[x]:
                ids.update(reachable[y])
                if len(ids) >= 2: break
            reachable[x] = tuple(sorted(ids)[:2])
            if q[x]:
                row["positive"] += 1
                continue
            if not ids: continue
            row["zero_below_positive"] += 1
            detectors = {y for y in up[x] if q[y]}
            if not detectors:
                row["undetected_zero"] += 1
                save("undetected_zero", x, min(ids))
            if len(ids) == 1:
                z, = ids
                row["singleton_gap_" + str(len(z)-len(x))] += 1
                if len(z) == len(x)+2:
                    save("singleton_gap_2", x, z, [y for y in covers[x] if z in covers[y]])

            diamonds = defaultdict(set)
            for y in covers[x]:
                for z in covers[y]:
                    if q[z]: diamonds[z].add(y)
            for z, mids in diamonds.items():
                assert len(mids) == 2
                inside, outside = bool(detectors & mids), bool(detectors - mids)
                kind = {(True,False): "middle_only", (False,True): "outside_only",
                        (True,True): "both", (False,False): "neither"}[inside,outside]
                row["diamonds_" + kind] += 1
                save("diamond_" + kind, x, z, mids)
        by_depth[c].update(row)
        counts.update(row)
    totals.update(counts)
    return L, counts

for i,j,k in product(range(1,4), repeat=3):
    rows[i,j,k] = run(i,j,k)
for (i,j,k), result in rows.items():
    assert result == rows[k,j,i]
    if i <= k:
        print((i,j,k), "L =", result[0], dict(sorted(result[1].items())))
print("TOTAL (all 27 triples):", dict(sorted(totals.items())))
print("CORANK 7 ONLY:", dict(sorted(by_depth[7].items())))
for kind, (_, example) in sorted(examples.items()):
    print(kind, example)
```
