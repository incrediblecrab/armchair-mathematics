```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt
import networkx as nx

def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

@lru_cache(maxsize=8192)
def transversals(rows):
    if 0 in rows:
        return ()
    covers = {0}
    used = []
    for row in sorted(rows, key=int.bit_count):
        if any(r & row == r for r in used):
            continue
        used.append(row)
        new = set()
        for m in covers:
            if m & row:
                new.add(m)
                continue
            for b in bits(row):
                x = m | b
                private = b
                for r in used[:-1]:
                    hit = x & r
                    if hit and hit & (hit - 1) == 0:
                        private |= hit
                if private == x:
                    new.add(x)
        covers = new
    return tuple(sorted(covers))

# Each edge weight lies in [floor(S/sqrt(p)), floor(S/sqrt(p))+1]/S.
S = 10**20
W = [0] + [isqrt(S*S // p) for p in range(1, 401)]

def score(products, q):
    ps = tuple(products)
    return sum(W[p] for p in ps) - S*q, ps, q

def radical_form(sc):
    _, ps, q = sc
    coeff = Counter({1: Fraction(-q)})
    for p, count in Counter(ps).items():
        k = next(k for k in range(isqrt(p), 0, -1) if p % (k*k) == 0)
        f = p // (k*k)
        coeff[f] += Fraction(count, k*f)
    return {f: c for f, c in coeff.items() if c}

def cmp(x, y):
    a, px, qx = x
    b, py, qy = y
    if a + len(px) < b:
        return -1
    if b + len(py) < a:
        return 1
    if radical_form(x) == radical_form(y):
        return 0
    scale = S
    while True:
        scale *= scale
        a = sum(isqrt(scale*scale // p) for p in px) - qx*scale
        b = sum(isqrt(scale*scale // p) for p in py) - qy*scale
        if a + len(px) < b:
            return -1
        if b + len(py) < a:
            return 1

def edge(u, v):
    return min(u, v), max(u, v)

def block(n, j, a, b, s, t):
    cycle = {edge(i, (i+1) % n) for i in range(n)}
    chords = {edge(0, (s*k) % n) for k in range(2, a+1)}
    chords |= {edge(j, (j+t*k) % n) for k in range(2, b+1)}
    return tuple(sorted(cycle | chords))

best = {}
cases, feasible, counts = Counter(), Counter(), Counter()
for n in range(11, 19):
    blocks = {}
    for s, j, a, b, t in product((1, -1), (1, n//3, n//2),
                                 (2, 6, 7), (2, 6, 7), (1, -1)):
        E = block(n, j, a, b, s, t)
        blocks.setdefault(E, (n, j, a, b, s, t))
    print("n, distinct labelled blocks, first-hub-positive blocks:",
          n, len(blocks), sum(spec[4] == 1 for spec in blocks.values()), flush=True)
    for E, spec in blocks.items():
        G = nx.Graph(E)
        distances = dict(nx.all_pairs_shortest_path_length(G))
        D = [[distances[c][w] for w in range(n)] for c in range(n)]
        ecc = list(map(max, D))
        r = min(ecc)
        deg = [G.degree(v) for v in range(n)]
        for inc in (1, 2):
            q = r + inc
            possible = [sum(1 << w for w in range(n) if D[c][w] == q-1)
                        for c in range(n)]
            for z in range(-1, n):  # -1 means no length-two arm
                keys = ["all", ("n", n), ("increase,long", inc, z >= 0)]
                if spec[4] == 1:
                    keys.append("first hub positive")
                cases.update(keys)
                rows = tuple(sorted({possible[c] for c in range(n)
                                     if ecc[c] < q and (z < 0 or D[c][z]+2 < q)}))
                covers = transversals(rows)
                if covers:
                    feasible.update(keys)
                for key in keys:
                    counts[key] += len(covers)
                longbit = (1 << z) if z >= 0 else 0
                for mask in covers:
                    assert not mask & longbit
                    armed = mask | longbit
                    d = [v + ((armed >> i) & 1) for i, v in enumerate(deg)]
                    ps = [d[u]*d[v] for u, v in E]
                    ps.extend(d[b.bit_length()-1] for b in bits(mask))
                    if z >= 0:
                        ps.extend((2*d[z], 2))
                    sc = score(ps, q)
                    for key in keys:
                        if key not in best or cmp(sc, best[key][0]) < 0:
                            best[key] = (sc, spec, z, mask)

for key in sorted(cases, key=str):
    record = best.get(key)
    print("scope, cases, feasible, minimal covers, min gap (display):",
          key, cases[key], feasible[key], counts[key],
          round(record[0][0]/S, 10) if record else None)

seen = set()
for key in ("all", "first hub positive", ("increase,long", 1, False),
            ("increase,long", 1, True), ("increase,long", 2, False),
            ("increase,long", 2, True)):
    if key not in best:
        continue
    sc, spec, z, mask = best[key]
    print("exact minimum", key, "coefficients of sqrt(f):",
          sorted((f, str(c)) for f, c in radical_form(sc).items()))
    if (spec, z, mask) in seen or key not in ("all", "first hub positive"):
        continue
    seen.add((spec, z, mask))
    n = spec[0]
    E = block(*spec)
    G = nx.Graph(E)
    cycle = {edge(i, (i+1) % n) for i in range(n)}
    units = [b.bit_length()-1 for b in bits(mask)]
    lengths = [2 if v == z else int(v in units) for v in range(n)]
    tips = list(range(n))
    k = n
    for v, length in enumerate(lengths):
        for _ in range(length):
            G.add_edge(tips[v], k)
            tips[v] = k
            k += 1
    ec = nx.eccentricity(G)
    pairs = Counter(edge(G.degree(u), G.degree(v)) for u, v in G.edges)
    direct = score([G.degree(u)*G.degree(v) for u, v in G.edges], sc[2])
    assert cmp(sc, direct) == 0 and min(ec.values()) >= sc[2]
    print("winner (n,j,a,b,sign0,signj), chords, long root, unit roots:",
          spec, sorted(set(E)-cycle), z, units)
    print("target, BFS eccentricities in label order, degree-pair counts:",
          sc[2], [ec[i] for i in range(k)], sorted(pairs.items()))
    boundary = sorted({w for u, v in E if lengths[u] != lengths[v] for w in (u, v)})
    for root in boundary:
        v = tips[root]
        H = G.copy()
        H.remove_node(v)
        eh = nx.eccentricity(H)
        rh = min(eh.values())
        after = score([H.degree(i)*H.degree(j) for i, j in H.edges], sc[2])
        print("boundary root, deleted tip (root if unarmed), new radius, centers, sign(R_after-R):",
              root, v, rh, sorted(i for i in H if eh[i] == rh), cmp(after, sc))
```
