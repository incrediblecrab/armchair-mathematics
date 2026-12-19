```python
from itertools import combinations
from math import comb
import numpy as np

# Bit x+7*y denotes (x,y) in Z/7 x Z/5, not a residue modulo 35.
FULL = (1 << 35) - 1
L = (0, 1, 3)
B0 = 127 ^ sum(1 << (-x % 7) for x in L)
D0 = (127 << 7) | sum(1 << x for x in L)
pairs = list(combinations(range(7, 35), 2))
iu, iv = np.array(pairs, dtype=np.intp).T - 7
powers = np.array([1 << (35 - k) for k in range(36)], dtype=np.int64)

def rowmap(a, c):
    return [sum(1 << ((a*x+c) % 7) for x in range(7) if r >> x & 1)
            for r in range(128)]

maps = {(a, c): rowmap(a, c) for a in (1, 2, 4) for c in range(7)}

def yroll(m):
    return ((m << 7) & FULL) | (m >> 28)

def translates(m):
    rows = [(m >> (7*y)) & 127 for y in range(5)]
    out = [0]*35
    for x in range(7):
        tab = maps[1, x]
        q = sum(tab[r] << (7*y) for y, r in enumerate(rows))
        for y in range(5):
            out[7*y+x] = q
            q = yroll(q)
    return out

def orbit(m):
    # Translating the target only translates S. Multipliers 1,2,4
    # permute the outer lines, fix the split point, and permute the pairs.
    rows = [(m >> (7*y)) & 127 for y in range(5)]
    for tab in maps.values():
        rr = [tab[r] for r in rows]
        for b in range(1, 5):
            q = sum(r << (7*((b*y) % 5)) for y, r in enumerate(rr))
            for _ in range(5):
                yield q
                q = yroll(q)

def unions(seq):
    out = [0]
    for w in seq:
        out += [s | w for s in out]
    return out

def flags(sign):
    lines = [sum(1 << ((x+sign*d) % 7) for d in L) for x in range(7)]
    def accept(h):
        return any(h & line == line for line in lines)
    # Zero, one, or two of the extra shifts are present.
    return [[accept(h & 126), accept(h), accept(h | 1)] for h in range(128)]

if hasattr(np, "bitwise_count"):
    pop = np.bitwise_count
else:
    lut = np.array([i.bit_count() for i in range(65536)], dtype=np.uint8)
    def pop(z):
        return lut[z & 65535] + lut[(z >> 16) & 65535] + lut[z >> 32]

def score(B, ok):
    t = translates(B)
    h = np.array(unions(t[:7]), dtype=np.uint64)
    extra = np.array(t[7:], dtype=np.uint64)
    e = np.concatenate((np.zeros(1, np.uint64), extra, extra[iu] | extra[iv]))
    f = powers[pop(e[:, None] | h[None, :])]
    # Invert seven coordinates jointly for all pairs, sharing repeated rows.
    for i in range(7):
        z = f.reshape(len(e), -1, 2, 1 << i)
        z[:, :, 0, :] -= z[:, :, 1, :]
    # Invert the remaining two coordinates. Each row of each array
    # now counts exact nine-shift traces for one fixed pair.
    both = f[29:]
    only_u = f[1+iu] - both
    only_v = f[1+iv] - both
    neither = f[0] - only_u - only_v - both
    return (neither[:, ok[0]].sum(axis=1) + only_u[:, ok[1]].sum(axis=1)
            + only_v[:, ok[1]].sum(axis=1) + both[:, ok[2]].sum(axis=1))

def audit(B, u, v, rule):
    # Independent scalar inversion of all 512 entries for the reported mask.
    t = translates(B)
    f = [1 << (35 - m.bit_count()) for m in unions(t[:7] + [t[u], t[v]])]
    for i in range(9):
        for j in range(512):
            if not (j >> i & 1):
                f[j] -= f[j | (1 << i)]
    assert min(f) >= 0 and sum(f) == 1 << 35
    accepted = [j for j in range(512) if rule[j & 127][(j >> 7).bit_count()]]
    assert all(j & k for j in accepted for k in accepted)
    return [sum(f[j] for j in accepted if j >> 7 == e) for e in range(4)]

def shell(base, d):
    ins = [1 << j for j in range(35) if base >> j & 1]
    outs = [1 << j for j in range(35) if not (base >> j & 1)]
    adds = [sum(q) for q in combinations(outs, d)]
    return {base ^ sum(r) ^ a for r in combinations(ins, d) for a in adds}

def run(kind, base, sign, d):
    rule = flags(sign)
    ok = np.array(rule, dtype=bool).T
    star = (1 << 31) if kind == "B" else 1024
    todo = shell(base, d)
    count = len(todo)
    assert count == comb(base.bit_count(), d)*comb(35-base.bit_count(), d)
    best = -1
    reps = wins = ties = covered = nbest = 0
    for m in sorted(todo):
        if m not in todo:
            continue
        same = todo.intersection(orbit(m))
        assert m in same
        mult = len(same)
        todo.difference_update(same)
        reps += 1
        covered += mult
        B = m if kind == "B" else FULL ^ m
        values = score(B, ok)
        wins += mult * int((values > star).sum())
        ties += mult * int((values == star).sum())
        top = int(values.max())
        if top >= best:
            if top > best:
                best = top
                nbest = 0
                arg = (m, *pairs[int(values.argmax())])
            nbest += mult * int((values == top).sum())
    assert not todo and covered == count
    m, u, v = arg
    B = m if kind == "B" else FULL ^ m
    parts = audit(B, u, v, rule)
    assert sum(parts) == best
    if d == 0:
        t = translates(B)
        f = [1 << (35-z.bit_count()) for z in unions(t[:7])]
        for i in range(7):
            for j in range(128):
                if not (j >> i & 1):
                    f[j] -= f[j | (1 << i)]
        unsplit = sum(f[j] for j in range(128) if rule[j][1])
        assert unsplit == star
        print(kind, "unsplit", unsplit)
    print(kind, "moves", d, "masks", count, "orbits", reps,
          "labelled_configs", count*len(pairs), "strict_wins", wins,
          "star_ties", ties, "max", best, "configs_at_max", nbest,
          "example_"+kind, [j for j in range(35) if m >> j & 1],
          "u,v", (u,v), "trace_sums(neither,u,v,both)", parts, flush=True)

for d in (0, 1, 2):
    run("B", B0, 1, d)
    run("D", D0, -1, d)
```
