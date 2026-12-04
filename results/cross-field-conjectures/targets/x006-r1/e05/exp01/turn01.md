```python
from itertools import product, combinations
from functools import reduce
from operator import and_
from collections import Counter
import numpy as np

goods = (2, 5, 3, 6, 4)
costs = (5, 3, 4, 2, 5)
assign = list(product(range(3), repeat=5))
A = np.array(assign, dtype=np.int16)
N = len(assign)
FULL = (1 << (N*N)) - 1

def swap(v, s):
    w = list(v)
    w[s:s+2] = w[s:s+2][::-1]
    return tuple(w)

def stream(i, weights, sign):
    d = np.zeros((6, N), dtype=np.int16)
    r = np.zeros_like(d)
    for h, w in enumerate(weights):
        own = A[:, h] == i
        d[h+1] = d[h] + sign*w*(1 - 3*own)
        r[h+1] = np.maximum(r[h], w*(~own if sign == 1 else own))
    return d, r

def row_grid(i, g, c):
    dg, rg = stream(i, g, 1)
    dc, rc = stream(i, c, -1)
    masks = []
    for j, k in product(range(6), repeat=2):
        ok = dg[j, :, None] + dc[k, None, :] <= 3*np.maximum(rg[j, :, None], rc[k, None, :])
        masks.append(int.from_bytes(np.packbits(ok, bitorder="little").tobytes(), "little"))
    return masks

cyc = assign.index((0, 1, 2, 0, 1))
for i, (p, b) in enumerate(((2, 5), (7, 3), (4, 9))):
    assert (reduce(and_, row_grid(i, (p,)*5, (b,)*5)) >> (N*cyc+cyc)) & 1

paths = {}
for positions in combinations(range(10), 5):
    word = ''.join('G' if h in positions else 'C' for h in range(10))
    j = k = 0
    cells = [0]
    for ch in word:
        j += ch == 'G'
        k += ch == 'C'
        cells.append(6*j+k)
    paths[word] = cells

base = row_grid(0, goods, costs)
variants = list(product(range(4), repeat=2))
cache = {(i,s): row_grid(i, swap(goods,s[0]), swap(costs,s[1]))
         for i in (1,2) for s in variants}
counts, gridcounts = Counter(), Counter()
hard = gridhard = None
common = FULL
for s, t in product(variants, repeat=2):
    cells = [x & y & z for x,y,z in zip(base, cache[1,s], cache[2,t])]
    allgrid = reduce(and_, cells)
    common &= allgrid
    q = allgrid.bit_count()
    gridcounts[q] += 1
    if gridhard is None or q < gridhard[0]:
        gridhard = (q,s,t,allgrid)
    for word, path in paths.items():
        feasible = FULL
        for h in path:
            feasible &= cells[h]
        n = feasible.bit_count()
        counts[n] += 1
        if hard is None or n < hard[0]:
            hard = (n,s,t,word,feasible,allgrid)

def witness(mask):
    low = (mask & -mask).bit_length()-1
    return tuple(tuple(i+1 for i in assign[h]) for h in divmod(low,N)) if mask else None

n,s,t,word,feasible,allgrid = hard
print("fixed shuffles: cases, zeros, min, min multiplicity, max:",
      sum(counts.values()), counts[0], min(counts), counts[min(counts)], max(counts))
print("first minimizer: swap starts (1-based goods,chore), word, path witness, all-grid count:",
      tuple(i+1 for i in s), tuple(i+1 for i in t), word, witness(feasible), allgrid.bit_count())
print("all-grid: templates, zeros, min, min multiplicity, max:",
      sum(gridcounts.values()), gridcounts[0], min(gridcounts), gridcounts[min(gridcounts)], max(gridcounts))
q, gs, gt, gm = gridhard
print("first all-grid minimizer and witness:", tuple(i+1 for i in gs), tuple(i+1 for i in gt), witness(gm))
print("assignments passing every grid point of every template:", common.bit_count())

def rows(s,t):
    return [(goods,costs)] + [(swap(goods,a),swap(costs,b)) for a,b in (s,t)]

# Independent disjoint-mask count from signed prefix utilities for the hardest shuffle.
dp = {0: 1}
menu_sizes, reach_sizes = [], []
for g,c in rows(s,t):
    gi,ci = iter(g),iter(c)
    u = [next(gi) if ch == 'G' else -next(ci) for ch in word]
    menu = []
    for mask in range(1024):
        total = own = repair = 0
        for h,v in enumerate(u):
            held = bool(mask & (1 << h))
            total += v
            own += v if held else 0
            repair = max(repair, -v if held else v)
            if 3*(own+repair) < total:
                break
        else:
            menu.append(mask)
    nxt = Counter()
    for x,mult in dp.items():
        for y in menu:
            if not x & y:
                nxt[x | y] += mult
    dp = nxt
    menu_sizes.append(len(menu))
    reach_sizes.append(len(dp))
print("minimizer direct menu sizes, reachable union counts, full-mask multiplicity:",
      menu_sizes, reach_sizes, dp.get(1023,0))
assert dp.get(1023,0) == n

if common:
    # Prefer identical recipient streams, then periodic streams, for a readable certificate.
    def key(h):
        x,y = (assign[z] for z in divmod(h,N))
        return (sum(a != b for a,b in zip(x,y)),
                sum(z[i] != z[i+3] for z in (x,y) for i in range(2)), h)
    bits = common
    ids = []
    while bits:
        bit = bits & -bits
        ids.append(bit.bit_length()-1)
        bits ^= bit
    h = min(ids,key=key)
    x,y = (assign[z] for z in divmod(h,N))
    worst = []
    for i in range(3):
        options = [(goods,costs)] if i == 0 else [(swap(goods,a),swap(costs,b)) for a,b in variants]
        margins = []
        for g,c in options:
            for j,k in product(range(6),repeat=2):
                if not j+k:
                    continue
                held = sum(g[l] for l in range(j) if x[l] == i) - sum(c[l] for l in range(k) if y[l] == i)
                r = max([0] + [g[l] for l in range(j) if x[l] != i] + [c[l] for l in range(k) if y[l] == i])
                margins.append(3*(held+r) - sum(g[:j]) + sum(c[:k]))
        worst.append(min(margins))
    assert min(worst) >= 0
    print("common witness (goods, chores), min nonempty tripled slack per row:", witness(1 << h), worst)
```
