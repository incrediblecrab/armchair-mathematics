```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic
import random
from pysat.solvers import Solver

rng = random.Random(131157)
end = monotonic() + 245
F = (1 << 11) - 1
pairs = list(combinations(range(13), 2))

def norm(x):
    return x ^ F if x & 1 else x

C = []
for d in range(0, F+1, 2):
    b = 0
    for s in range(0, F+1, 2):
        t = F ^ s
        if d & s in (0, s):
            b |= 1 << (s >> 1)
        if d & t in (0, t):
            b |= 1 << (1024 + (s >> 1))
    C.append(b)

def defect(rows):
    a = b = 0
    for i, j in pairs:
        t = C[(rows[i] ^ rows[j]) >> 1]
        b |= a & t
        a |= t
    return (b & (b >> 1024)).bit_count()

def verify(rows):
    h = Counter()
    for s in range(0, F+1, 2):
        def count(u):
            bins = Counter(min(x & u, (~x) & u) for x in rows)
            return sum(comb(n, 2) for n in bins.values())
        h[min(count(s), count(F ^ s))] += 1
    assert len(rows) == 13 and max(h) <= 1 and sum(h.values()) == 1024
    print("SAT witness, bit j is column j:", rows)
    print("independent minimum-side collision histogram:", sorted(h.items()))

def rot(x, n, j):
    return ((x << j) | (x >> (n-j))) & ((1 << n)-1)

# Any ordered pair of deleted coordinates can be moved to 0,1 by
# an affine permutation of the 13-cycle. Translating the block just
# permutes rows, and complementing it flips signs.
pool = []
hist = Counter()
witness = None
for v in range(1, 1 << 13):
    if v.bit_count() > 6:
        continue
    orbit = [rot(v, 13, j) for j in range(13)]
    if v != min(orbit):
        continue
    rows = [norm(x >> 2) for x in orbit]
    score = defect(rows)
    hist[score] += 1
    pool.append((score, rng.random(), rows))
    if not score:
        witness = rows
        break
print("punctured cyclic templates:", sum(hist.values()),
      "lowest defect counts:", sorted(hist.items())[:8], flush=True)

v = sum(1 << j for j in (1,3,4,5,9))
paley = [0] + [norm(rot(v, 11, j)) for j in range(11)]
ph = Counter()
ppool = []
if witness is None:
    for x in range(0, F+1, 2):
        if x in paley:
            continue
        rows = paley + [x]
        score = defect(rows)
        ph[score] += 1
        ppool.append((score, rng.random(), rows))
        if not score:
            witness = rows
            break
print("one-row Paley extensions, lowest defect counts:", sorted(ph.items())[:8],
      flush=True)

def repair(rows, drop, budget):
    # Rebuild k complete columns. z[c,p] is the XOR of the two
    # row entries for pair p in new column c.
    k = len(drop)
    keep = [j for j in range(11) if j not in drop]
    m = len(keep)
    old = [sum(((x >> j) & 1) << t for t,j in enumerate(keep)) for x in rows]
    ds = [old[i] ^ old[j] for i,j in pairs]
    clauses = []
    top = 0
    def fresh():
        nonlocal top
        top += 1
        return top
    z = []
    entries = []
    for c in range(k):
        x = [0] + [fresh() for _ in range(12)]
        entries.append(x)
        col = []
        for i,j in pairs:
            if i == 0:
                col.append(x[j])
            else:
                a,b,t = x[i],x[j],fresh()
                clauses.extend(([a,b,-t],[-a,-b,-t],[a,-b,t],[-a,b,t]))
                col.append(t)
        z.append(col)
    cache = {}
    def surviving(u):
        if u not in cache:
            assert u
            cache[u] = [(p, int((d & u) == u)) for p,d in enumerate(ds)
                        if (d & u) in (0,u)]
        return cache[u]
    def forbid_two(pp, newmask, gate):
        # If both old projected pairs still collide, their new XORs
        # must all match the orientations determined on old columns.
        active = [z[c] for c in range(k) if (newmask >> c) & 1]
        prefix = [] if gate is None else [gate]
        for (p,s),(q,t) in combinations(pp,2):
            cl = prefix.copy()
            for col in active:
                cl.extend(((-1 if s else 1)*col[p], (-1 if t else 1)*col[q]))
            clauses.append(cl)
    om = (1 << m)-1
    nm = (1 << k)-1
    for size in (7,6):
        for cc in combinations(range(11),size):
            mask = sum(1 << c for c in cc)
            u, v = mask & om, mask >> m
            p = surviving(u)
            if len(p) < 2:
                continue
            if size == 7:
                # The four-column complement has only eight sign classes.
                if v == 0:
                    return None, "forced"
                forbid_two(p,v,None)
            else:
                q = surviving(om ^ u)
                if len(q) < 2:
                    continue
                w = nm ^ v
                if not v:
                    forbid_two(q,w,None)
                elif not w:
                    forbid_two(p,v,None)
                else:
                    g = fresh()
                    forbid_two(p,v,g)
                    forbid_two(q,w,-g)
    with Solver(name="g4", bootstrap_with=clauses) as sat:
        sat.conf_budget(budget)
        res = sat.solve_limited()
        if res is not True:
            return None, "restricted UNSAT" if res is False else "cutoff"
        pos = set(l for l in sat.get_model() if l > 0)
        out = [norm(y | sum(int(entries[c][i] in pos) << (m+c) for c in range(k)))
               for i,y in enumerate(old)]
        assert defect(out) == 0
        return out, "SAT"

templates = [r for _,_,r in sorted(pool)[:32]] + [r for _,_,r in sorted(ppool)[:18]]
stats = Counter()
seen = set()
attempt = 0
while witness is None and monotonic() < end:
    attempt += 1
    k = (2,3,3,4,4)[attempt % 5]
    rows = templates[rng.randrange(len(templates))]
    drop = tuple(sorted(rng.sample(range(11),k)))
    key = (tuple(rows),drop)
    if key in seen:
        continue
    seen.add(key)
    witness, status = repair(rows, drop, 1500 if k < 4 else 3000)
    stats[k,status] += 1
print("column-repair SAT results:", sorted(stats.items()))
if witness is not None:
    verify(witness)
else:
    print("No global sign certificate; these SAT instances fixed columns.")
```
