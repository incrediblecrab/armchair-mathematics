```python
# Resolve the 384 versus 385 discrepancy at width seven by counting exact
# orbits under prefix-column and tagged-row permutations, not just lex forms.
import itertools
from functools import lru_cache
import numpy as np

q = 3**7
powers = 3**np.arange(6, -1, -1)
D = (np.arange(q)[:, None] // powers % 3).astype(np.int8)
p = (D == 1).sum(axis=1).astype(np.int8)
m = (D == 2).sum(axis=1).astype(np.int8)
T = np.zeros((1, 1), dtype=np.int16)
for _ in range(7):
    blocks = [T + i*len(T) for i in range(3)]
    T = np.block([[blocks[(i+j) % 3] for j in range(3)] for i in range(3)])

def bits(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

ids = np.flatnonzero((p+2*m) % 3 == 2).tolist()
cand = sorted((f, int(p[v]), int(m[v]), v) for v in ids for f in range(3))
V = np.array([c[3] for c in cand], dtype=np.int16)
F = np.array([c[0] for c in cand], dtype=np.int8)
enc = [3*v + f for f, _, _, v in cand]
allbits = (1 << len(cand))-1
le = [bits(D[V,i] <= D[V,i+1]) for i in range(6)]
ties = [sum(1 << i for i in range(6) if row[i] == row[i+1]) for row in D[V]]

@lru_cache(None)
def colmask(t):
    x = allbits
    for i in range(6):
        if t >> i & 1:
            x &= le[i]
    return x

@lru_cache(None)
def permit(v, a, b, f):
    w = T[v, V]
    P, M = p[w] + a, m[w] + b
    z = (f + F) % 3 == 0
    return bits(((P != M) | z) & (((P+2*M != 15) & (2*P+M != 15)) | ~z))

layers = [set() for _ in range(6)]
def walk(rows, t, last, words):
    k = len(rows)
    layers[k].add(rows)
    if k == 5:
        return
    vs, ps, ms, fs = words
    mask = colmask(t) & (allbits << last)
    for v, a, b, f in zip(vs.tolist(), ps.tolist(), ms.tolist(), fs.tolist()):
        mask &= permit(v, a+1, b, f)
        if not mask:
            return
    while mask:
        lb = mask & -mask
        mask ^= lb
        i = lb.bit_length()-1
        v, f = int(V[i]), int(F[i])
        W = None if k == 4 else (
            np.r_[vs, T[vs,v], T[vs,T[v,v]]],
            np.r_[ps, ps+1, ps], np.r_[ms, ms, ms+1],
            np.r_[fs, (fs+f)%3, (fs+2*f)%3])
        walk(rows+(enc[i],), t & ties[i], i, W)

z = np.zeros(1, dtype=np.int8)
walk((), 63, 0, (z.astype(np.int16), z, z, z))
print("input double-lex counts", list(map(len, layers)), flush=True)
permit.cache_clear()

# For each order of the rows, sorting the seven column tuples is the
# unique lex-minimal column order. Thus this lists the whole orbit modulo
# prefix permutations, including cases with repeated columns or rows.
digits = [tuple(map(int, row)) for row in D.tolist()]
number = {row: i for i, row in enumerate(digits)}
def orientations(rows):
    out = set()
    for perm in set(itertools.permutations(rows)):
        cols = sorted(zip(*(digits[c//3] for c in perm)))
        out.add(tuple(3*number[r] + c%3 for r,c in zip(zip(*cols), perm)))
    return out

fields = {c: dict(f=c%3, p=int(p[c//3]), m=int(m[c//3]), v=c//3)
          for c in enc}
rules = list(itertools.permutations("fpmv"))
ranks = {}
for r in rules:
    order = sorted(enc, key=lambda c: tuple(fields[c][i] for i in r))
    ranks[r] = {c:i for i,c in enumerate(order)}
history = {r: [1] for r in rules}
for k in range(1, 6):
    pending = layers[k].copy()
    orbit_count = 0
    counts = dict.fromkeys(rules, 0)
    while pending:
        row = pending.pop()
        O = orientations(row)
        assert row in O
        pending.difference_update(O)
        orbit_count += 1
        for perm in O:
            edges = tuple(zip(perm, perm[1:]))
            for r, rank in ranks.items():
                if all(rank[a] <= rank[b] for a,b in edges):
                    counts[r] += 1
    assert counts[tuple("fpmv")] == len(layers[k])
    for r in rules:
        history[r].append(counts[r])
    print("depth", k, "exact_permutation_orbits", orbit_count, flush=True)
old = [1,26,862,6972,5209,384]
print("orders_matching_reported_layers",
      ["".join(r) for r,h in history.items() if h == old])
print("orders_with_384_terminal_forms",
      {"".join(r): h for r,h in history.items() if h[-1] == 384})
```
