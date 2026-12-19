```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product

def edge(u, v):
    if u > v:
        u, v = v, u
    return 1 << (v * (v - 1) // 2 + u)

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

pairs = [(u, v) for v in range(17) for u in range(v)]
endpoints = [(1 << u) | (1 << v) for u, v in pairs]

@lru_cache(100000)
def support(w):
    a = 0
    for b in bits(w):
        a |= endpoints[b.bit_length() - 1]
    return a

@cache
def compression(a):
    vs = [b.bit_length() - 1 for b in bits(a)]
    return {edge(u, v): edge(i, j) for j, v in enumerate(vs)
            for i, u in enumerate(vs[:j])}

orders = list(permutations(range(5)))
valid = set()
for p in orders:
    d = 1023 ^ sum(edge(u, v) for u, v in zip(p, p[1:]))
    q = d
    while q:
        valid.add(q)
        q = (q - 1) & d
valid.add(0)
assert sum(q.bit_count() == 6 for q in valid) == 60

@lru_cache(150000)
def embeds(w):
    a = support(w)
    if a.bit_count() > 5:
        return False
    tab = compression(a)
    return sum(tab[b] for b in bits(w)) in valid

@lru_cache(150000)
def repairs(w):
    # -1 means the original already contains the target for this omission.
    if support(w).bit_count() > 7:
        return 0
    if w.bit_count() <= 6 and embeds(w):
        return -1
    return sum(b for b in bits(w) if embeds(w ^ b))

# Label the repaired edge 01. Quotient the five path labels by permutations
# preserving that unordered pair. Both endpoints must have degree six in F.
stab = [p for p in orders if max(p[:2]) == 1]
def canonical(w):
    return min(sum(edge(p[i], p[j]) for i, j in pairs[:10] if w & edge(i, j))
               for p in stab)

roots = sorted({canonical(q | 1) for q in valid
                if q.bit_count() in (5, 6) and not q & 1},
               key=lambda w: (w.bit_count(), w))
print("rooted restored five-vertex templates by edge count:",
      sorted(Counter(w.bit_count() for w in roots).items()), flush=True)

# For each row-sum vector store all multisets of nonempty S-neighborhoods.
# R = 5..8; S = 9..8+s. A singleton neighborhood cannot repeat.
packs = defaultdict(lambda: defaultdict(list))
members = [tuple(i for i in range(4) if t >> i & 1) for t in range(16)]
cross = [[sum(edge(5+i, 9+j) for i in members[t]) for t in range(16)]
         for j in range(8)]
def gen_s(start, s, c, w):
    if s >= 4:
        packs[c][s].append(w)
    if s == 8:
        return
    for t in range(start, 16):
        if any(c[i] == 3 for i in members[t]):
            continue
        cc = tuple(c[i] + ((t >> i) & 1) for i in range(4))
        gen_s(t + int(t.bit_count() == 1), s+1, cc, w | cross[s][t])
gen_s(1, 0, (0, 0, 0, 0), 0)

all_cross = [sum(edge(5+i, 9+j) for i in members[t] for j in range(8))
             for t in range(16)]
omits = []
for Q in combinations(range(9), 4):
    a = sum(1 << v for v in Q)
    inside = sum(edge(u, v) for u, v in combinations(Q, 2))
    outside = sum(edge(u, v) for u, v in combinations(range(9), 2)
                  if not a & ((1 << u) | (1 << v)))
    omits.append((a, inside, outside, 15 ^ (a >> 5)))
assert len(omits) == 126

@cache
def high_tests(h):
    vs = [i for i in range(9) if h >> i & 1]
    return tuple(sum(edge(i, j) for j in vs if i != j) for i in vs)

@cache
def row_info(c):
    active = sum(1 << i for i in range(4) if c[i])
    return tuple((t & active, max((c[i] for i in members[t]), default=0))
                 for t in range(16))

def certificate(s, m, f):
    # Independent verifier: all four-subsets of the entire graph, then path
    # permutations. Does not use the core restriction or embedding lookup.
    n = s+9
    es = [(*pairs[b.bit_length()-1], b) for b in bits(f)]
    assert len(es) == m and m > 36-7
    witnesses = {}
    def path(w, kept):
        live = {v for u, z, b in es if w & b for v in (u, z)}
        if len(live) > 5:
            return None
        five = sorted(live) + [v for v in kept if v not in live][:5-len(live)]
        return next((p for p in permutations(five)
                     if all(not w & edge(u, v) for u, v in zip(p, p[1:]))), None)
    for Q in combinations(range(n), 4):
        kept = [v for v in range(n) if v not in Q]
        w = sum(b for u, v, b in es if u not in Q and v not in Q)
        if w.bit_count() > 7:
            continue
        assert path(w, kept) is None
        for b in bits(w):
            if b not in witnesses:
                p = path(w ^ b, kept)
                if p is not None:
                    witnesses[b] = (Q, p)
    assert set(witnesses) == set(bits(f))
    print("CANDIDATE s,k,n,m =", (s, 5, n, m),
          "F edges =", [(u, v) for u, v, b in es],
          "witnesses (edge, omitted four, ordered path) =",
          [((u,v), *witnesses[b]) for u,v,b in es], flush=True)

row_edges = [[sum(edge(i, 5+r) for i in range(5) if z >> i & 1)
              for z in range(32)] for r in range(4)]
nibbles = [sum(((z >> i) & 1) << (4*i) for i in range(5)) for z in range(32)]
generated, high_rejected = Counter(), Counter()
hist = defaultdict(Counter)

def run(p, m, case):
    # 24 + |E(F[path])| - m equals |E(F[R])| plus the degree deficit of R.
    # Label exceptional rows first; sort interchangeable rows' path masks.
    if case == "ordinary":
        rd, internal, groups = (6,6,6,6), 0, (4,)
    elif case == "deficit":
        rd, internal, groups = (5,6,6,6), 0, (1,3)
    else:
        rd, internal, groups = (6,6,6,6), edge(5,6), (2,2)
    avail = tuple(rd[r] - int(bool(internal) and r < 2) for r in range(4))
    choices = []
    pos = 0
    for g in groups:
        masks = [z for z in range(32) if 0 <= avail[pos]-z.bit_count() <= 3]
        choices.append(list(combinations_with_replacement(masks, g)))
        pos += g
    pd = [sum(bool(p & edge(i,j)) for j in range(5) if j != i) for i in range(5)]
    base_deg = sum(d << (4*i) for i,d in enumerate(pd))
    for parts in product(*choices):
        rows = sum(parts, ())
        code = base_deg + sum(nibbles[z] for z in rows)
        if code & 255 != 0x66:
            continue
        deg = tuple((code >> (4*i)) & 15 for i in range(5)) + rd
        if max(deg) > 6:
            continue
        c = tuple(avail[r]-z.bit_count() for r,z in enumerate(rows))
        pools = packs.get(c)
        if not pools:
            continue
        core = p | internal | sum(row_edges[r][z] for r,z in enumerate(rows))
        assert core.bit_count() + sum(c) == m
        high = sum(1 << i for i,d in enumerate(deg) if d == 6)
        for s, pool in pools.items():
            generated[s,m] += len(pool)
        if any((core & mask).bit_count() < 2 for mask in high_tests(high)):
            for s, pool in pools.items():
                high_rejected[s,m] += len(pool)
            continue

        low = sum(1 << i for i,d in enumerate(deg) if d < 5)
        five = 511 ^ (high | low)
        budget = 31-m
        info = row_info(c)
        fixed = 0
        variable = set()
        for a, inside, outside, retained_rows in omits:
            if a & low or (a & five).bit_count() + (core & inside).bit_count() > budget:
                continue
            w = core & outside
            t, lower_s = info[retained_rows]
            # One edge deletion can remove at most two nonisolated vertices.
            if (support(w) | (t << 5)).bit_count() + lower_s > 7:
                continue
            if t:
                variable.add((w, all_cross[t]))
            else:
                h = repairs(w)
                if h == -1:
                    fixed = -1
                    break
                fixed |= h
        for s, pool in pools.items():
            out = hist[s,m]
            if fixed == -1 or not variable:
                hits = -1 if fixed == -1 else fixed.bit_count()
                out[hits] += len(pool)
                if hits == m:
                    certificate(s, m, core | pool[0])
                continue
            for sr in pool:
                won = fixed
                for w, mask in variable:
                    h = repairs(w | (sr & mask))
                    if h == -1:
                        won = -1
                        break
                    won |= h
                hits = -1 if won == -1 else won.bit_count()
                out[hits] += 1
                if hits == m:
                    certificate(s, m, core | sr)

for idx, p in enumerate(roots, 1):
    for m in (30, 31):
        gap = 24 + p.bit_count() - m
        for case in {0: ("ordinary",), 1: ("deficit", "internal")}.get(gap, ()):
            run(p, m, case)
    print("completed template", idx, "of", len(roots), flush=True)

print("Counts are rooted configurations, not isomorphism classes.")
print("s m generated degree6_neighbor_reject already_contains copy_free max_repairs attaining_max saturated")
for s in range(4,9):
    for m in (30,31):
        h = hist[s,m]
        assert generated[s,m] == high_rejected[s,m] + sum(h.values())
        best = max((x for x in h if x >= 0), default=None)
        print(s, m, generated[s,m], high_rejected[s,m], h[-1],
              sum(v for x,v in h.items() if x >= 0), best,
              h[best] if best is not None else 0, h[m])
```
