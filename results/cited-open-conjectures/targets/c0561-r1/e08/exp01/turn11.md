```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from time import monotonic

# Prove or disprove the sharp endpoint 168/5 for punctured four-layers
# with small connected hole components (no symmetry assumption on H).
pc = int.bit_count
U = 511
L = [x for x in range(512) if pc(x) == 4]
idx = {x:i for i,x in enumerate(L)}
bit = [1 << i for i in range(126)]
cap = 16
start = monotonic()

def sub(x):
    y = x
    while True:
        yield y
        if not y: break
        y = (y-1)&x

def elements(m):
    while m:
        b = m&-m
        yield b.bit_length()-1
        m -= b

cells = {}
gen = set()
adj = []
nbr = []
for x in L:
    adj.append(sum(bit[i] for i,y in enumerate(L) if pc(x&y) >= 3))
    nbr.append(sum(bit[i] for i,y in enumerate(L) if not x&y))
for x in range(512):
    s = pc(x)
    if s > 4: continue
    cs = []
    for z in sub(x):
        c = sum(bit[i] for i,y in enumerate(L) if y&x == z)
        cs.append(c)
        if pc(c) <= cap and (s < 4 or z != x):
            gen.add(c)
    cells[x] = cs
gen = sorted(gen)
print("candidate missing trace cells by cardinality", sorted(Counter(map(pc,gen)).items()), flush=True)

def evaluate(hole):
    h = [0]*5
    t = 0
    for x,cs in cells.items():
        if all(c & ~hole for c in cs):
            h[pc(x)] += 1
            if pc(x) == 4 and nbr[idx[x]] & hole: t += 1
    D = sum(w*n for w,n in zip((252,224,189,144,84),h))-252*(126-pc(hole))
    return D,t,h

@lru_cache(maxsize=60000)
def canon(H):
    sets = [L[i] for i in elements(H)]
    # Refine vertex colors by the multisets of colored edges at each vertex.
    col = [0]*9
    while True:
        desc = [[] for _ in col]
        for x in sets:
            vs = list(elements(x))
            sig = tuple(sorted(col[i] for i in vs))
            for i in vs: desc[i].append(sig)
        sigs = [(col[i],tuple(sorted(d))) for i,d in enumerate(desc)]
        palette = {v:j for j,v in enumerate(sorted(set(sigs)))}
        c = [palette[v] for v in sigs]
        if len(set(c)) == len(set(col)): break
        col = c
    groups = [[i for i in range(9) if c[i] == j] for j in sorted(set(c))]
    # Transpositions fixing the hypergraph may be quotiented out exactly.
    opts = []
    for group in groups:
        twins = []
        for v in group:
            for g in twins:
                w = g[0]
                flip = (1<<v)|(1<<w)
                if all(pc(x&flip)!=1 or H & bit[idx[x^flip]] for x in sets):
                    g.append(v)
                    break
            else: twins.append([v])
        if len(twins) == 1: opts.append([tuple(group)])
        else:
            opts.append([p for p in permutations(group)
                         if all(p.index(a)<p.index(b) for g in twins for a,b in zip(g,g[1:]))])
    best = None
    for parts in product(*opts):
        p = sum(parts,())
        f = [0]*9
        for j,i in enumerate(p): f[i] = 1<<j
        z = sum(bit[idx[sum(f[i] for i in elements(x))]] for x in sets)
        if best is None or z < best: best = z
    return best

# Reduction: retain one missing trace cell for every unshattered root of
# rank <4 and every PRESENT unshattered four-set. Add all other holes back.
# Restoring q free holes creates at most q new shattered four-sets and no
# other shattered roots, and at most 5q old t-marks lose their hole witness.
# Thus 5D-168t cannot increase under restoration.
#
# Each retained cell is connected in J(9,4). Upon decomposing a core into
# connected hole components, lost shatters are subadditive, and every t-mark
# of the full family is a mark for a single component in isolation. Hence
# 5D-168t for the union is at least the sum of the component margins.
levels = [set() for _ in range(cap+1)]
for c in gen: levels[pc(c)].add(canon(c))
single = evaluate(1)
assert single[:2] == (168,5)
print("one free hole:",single,flush=True)
for m in range(1,cap+1):
    best = None
    ratios = []
    for H in levels[m]:
        D,t,h = evaluate(H)
        margin = 5*D-168*t
        if best is None or margin < best[0]: best = (margin,H,D,t,h)
        if t: ratios.append(Fraction(D,t))
    if best:
        margin,H,D,t,h = best
        print("holes",m,"connected core orbits",len(levels[m]),
              "min 5D-168t",margin,"min D/t",str(min(ratios)) if ratios else None,
              "margin minimizer (hole masks,D,t,h)",([L[i] for i in elements(H)],D,t,h),
              "seconds",round(monotonic()-start,1),flush=True)
        if margin < 0: break
    if monotonic()-start > 240:
        print("all levels through",m,"exhaustively checked; larger levels not certified",flush=True)
        break
    if m == cap: continue
    for H in levels[m]:
        touch = 0
        for i in elements(H): touch |= adj[i]
        raw = {H|c for c in gen if c&touch and c&~H and pc(H|c)<=cap}
        for z in raw: levels[pc(z)].add(canon(z))
else:
    print("sharp D >= (168/5)t certified whenever every original hole component has at most",cap,"vertices")
```
