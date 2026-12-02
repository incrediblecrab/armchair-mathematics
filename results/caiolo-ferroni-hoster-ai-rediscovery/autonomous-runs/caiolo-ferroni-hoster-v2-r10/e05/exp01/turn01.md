```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product

edges = list(combinations(range(1, 5), 2))
graphic = {}
for p in product(range(4), repeat=4):
    m = sum(1 << i for i, (u, v) in enumerate(edges) if p[u-1] == p[v-1])
    graphic[m] = 4 - len(set(p))
assert len(graphic) == 15

def gamma(flags):
    beta = flags.copy()
    for i in range(5):
        bit = 1 << i
        for m in range(32):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [0, 0, 0]
    for s in range(16):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[31 ^ s]
    return tuple(g)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def search(a):
    line = (1 << a) - 1
    flat_type = {}
    rank = {}
    rep = {}
    for e, l, b in product(graphic, [0, line] + [1 << i for i in range(a)], range(16)):
        f = e | (l << 6) | (b << (6+a))
        q, h, k = graphic[e], min(2, l.bit_count()), b.bit_count()
        t = (q, e.bit_count(), h, k)
        flat_type[f] = t
        rank[f] = q + h + k
        rep.setdefault(t, f)
    E = (1 << (10+a)) - 1

    # Lower-flat multiplicities for one representative per automorphism orbit.
    lower = {}
    for t, f in rep.items():
        by_rank = [Counter() for _ in range(10)]
        for u, v in flat_type.items():
            if u != f and u & f == u:
                by_rank[rank[u]][v] += 1
        lower[t] = by_rank

    @cache
    def flag(t, m):
        if not m:
            return 1
        j = m.bit_length()
        rest = m ^ (1 << (j-1))
        return sum(n * flag(v, rest) for v, n in lower[t][j].items())

    base = gamma([flag(flat_type[E], m) for m in range(32)])
    candidates = sorted((f for f in rank if 6 <= rank[f] < 9),
                        key=lambda f: (flat_type[f], f))
    types = sorted({flat_type[f] for f in candidates})
    type_id = {t: i for i, t in enumerate(types)}
    ids = [type_id[flat_type[f]] for f in candidates]
    delta = []
    for t in types:
        df = [0]*32
        for m in range(16):
            df[16 | m] = flag(t, m) - sum(
                n * flag(v, m) for v, n in lower[t][5].items())
        delta.append(gamma(df))

    n = len(candidates)
    groups = [0]*len(types)
    adj = [0]*n
    for i, f in enumerate(candidates):
        groups[ids[i]] |= 1 << i
        for j in range(i+1, n):
            if rank[f & candidates[j]] <= 4:
                adj[i] |= 1 << j

    # Each labeled clique is counted once (i < j < k). Aggregate only
    # after checking compatibility of actual flats, not merely their types.
    count = Counter({(): 1})
    witness = {(): ()}
    for i, f in enumerate(candidates):
        s = (ids[i],)
        count[s] += 1
        witness.setdefault(s, (i,))
        for j in bits(adj[i]):
            p = s + (ids[j],)
            count[p] += 1
            witness.setdefault(p, (i, j))
            common = adj[i] & adj[j]
            if common:
                for h in range(ids[j], len(types)):
                    cs = common & groups[h]
                    if cs:
                        key = p + (h,)
                        count[key] += cs.bit_count()
                        if key not in witness:
                            witness[key] = (i, j, (cs & -cs).bit_length()-1)

    totals = [0]*4
    best = [None]*4
    min_coeff = [None]*3
    max_probe = {d: None for d in (1, 2, 3, 4, 5, 6)}
    for key, multiplicity in count.items():
        k = len(key)
        totals[k] += multiplicity
        g = tuple(base[h] + sum(delta[t][h] for t in key) for h in range(3))
        A, B, C = g
        assert B != 0
        for h, z in enumerate(g):
            if min_coeff[h] is None or z < min_coeff[h]:
                min_coeff[h] = z
        for d in max_probe:
            z = d*d*A - d*B + C
            if max_probe[d] is None or z > max_probe[d]:
                max_probe[d] = z
        D = B*B - 4*A*C
        ratio = Fraction(D, B*B)
        if best[k] is None or ratio < best[k][0]:
            best[k] = (ratio, g, D, key)

    def decode(f):
        return ([edges[i] for i in bits(f & 63)],
                [i+1 for i in bits((f >> 6) & line)],
                [i+1 for i in bits(f >> (6+a))])

    print("a =", a, "candidate flats =", n, "single-flat types =", len(types))
    print("labeled packings by size =", totals, "feasible type multisets =", len(count))
    print("baseline G =", base, "coordinatewise minima =", min_coeff)
    print("max d^2 G(-1/d) =", max_probe)
    for k, (ratio, g, D, key) in enumerate(best):
        print("size", k, "min ratio", ratio, "G", g, "disc", D)
    ratio, g, D, key = min(best, key=lambda row: row[0])
    print("minimizing packing (K4 edges, line points, free points) =",
          [decode(candidates[i]) for i in witness[key]], flush=True)

for a in (3, 5, 7):
    search(a)
```
