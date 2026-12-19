```python
from collections import Counter
from itertools import combinations, product
from math import comb

def experiment(p):
    O = (0, 0, 0)
    E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

    def neg(v):
        return tuple(-x % p for x in v)

    def norm(v):
        k = pow(next(x for x in v if x), -1, p)
        return tuple(x * k % p for x in v)

    def directions(points):
        return sorted({
            norm(tuple((y - x) % p for x, y in zip(a, b)))
            for a, b in combinations(points, 2)
        })

    def certificate(points):
        assert len(points) == len(set(points)) == p
        assert {O, *E} <= set(points)
        assert set(map(neg, points)) == set(points)
        a, b, c = E
        det = sum(a[i] * (b[(i+1)%3]*c[(i+2)%3] - b[(i+2)%3]*c[(i+1)%3])
                  for i in range(3)) % p
        assert det != 0
        ds = directions(points)
        return dict(points=sorted(points), frame=(O, *E), det=det, d=len(ds), directions=ds)

    if p == 13:
        H = (1, 5, 8, 12)
        control = certificate([O] + [tuple(h*x for x in e) for e in E for h in H])
        expected = set(E) | {
            tuple((a+h*b) % p for a, b in zip(e, f))
            for e, f in combinations(E, 2) for h in H
        }
        assert control["directions"] == sorted(expected) and control["d"] == 15
        print("subgroup control:", control)

    vectors = list(product(range(p), repeat=3))[1:]
    labels = sorted({norm(v) for v in vectors})
    bits = {v: 1 << i for i, v in enumerate(labels)}
    bit = {v: bits[norm(v)] for v in vectors}

    def cross(v, w):
        x, y, z = v
        a, b, c = w
        return (bit[((x-a)%p, (y-b)%p, (z-c)%p)] |
                bit[((x+a)%p, (y+b)%p, (z+c)%p)])

    base = (O, *E, *map(neg, E))
    base_mask = sum(bits[v] for v in directions(base))
    reps = [v for v in vectors if v < neg(v) and v not in base]
    needed = (p-len(base)) // 2
    print("p =", p, "free antipodal pairs =", len(reps),
          "normalized completions before pruning =", comb(len(reps), needed))

    singles = []
    for v in reps:
        mask = base_mask | bit[v]
        for e in E:
            mask |= cross(v, e)
        singles.append((v, mask))

    def search(cap):
        eligible = [(v, m) for v, m in singles if m.bit_count() <= cap]
        surviving = [0] * (needed+1)
        hist = Counter()
        witnesses = {}

        def visit(start, chosen, mask):
            depth = len(chosen)
            surviving[depth] += 1
            if depth == needed:
                d = mask.bit_count()
                hist[d] += 1
                if d not in witnesses or d <= p:
                    pts = base + chosen + tuple(map(neg, chosen))
                    cert = certificate(pts)
                    assert cert["directions"] == [v for v in labels if mask & bits[v]]
                    witnesses.setdefault(d, cert)
                    if d <= p:
                        print("COUNTEREXAMPLE:", cert)
                return
            for i in range(start, len(eligible)):
                v, vm = eligible[i]
                m = mask | vm
                if m.bit_count() > cap:
                    continue
                for w in chosen:
                    m |= cross(v, w)
                    if m.bit_count() > cap:
                        break
                else:
                    visit(i+1, chosen+(v,), m)

        visit(0, (), base_mask)
        print("cap =", cap, "surviving subsets by number of free pairs =", surviving,
              "final direction histogram =", dict(sorted(hist.items())))
        return witnesses

    search(p)
    # These caps have explicit upper-bound witnesses: add ±2e1, ±3e1
    # at p=11, or use the subgroup control at p=13.
    witnesses = search(17 if p == 11 else 15)
    assert witnesses
    print("exact minimum and witness:", witnesses[min(witnesses)])

for p in (11, 13):
    experiment(p)
```
