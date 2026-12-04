```python
from itertools import product, combinations
from functools import cache
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc

# Exact full-mask tables for arbitrary sequences of shell masks.
# Turn 4 proved that an active child accepts *every* external supply
# iff its three corner colors obey its outer-pair inequalities.
# Thus only the first two masks can affect the exact exported masks.
C = range(4)
triples = list(product(C, repeat=3))
reps = [(0,0,0), (0,0,1), (0,1,0), (0,1,1), (0,1,2)]
faces = [tuple(j for j in range(3) if j != i) + (3+i,) for i in range(3)]
faces += [tuple(3+j for j in range(3) if j != i) + (i,) for i in range(3)]
bits = np.array([1 << x for x in C], dtype=np.uint16)
pop = np.array([i.bit_count() for i in range(16)])

def cmask(xs):
    return sum(1 << x for x in set(xs))

def pack(a):
    return a[...,0] | (a[...,1] << 4) | (a[...,2] << 8)

@cache
def guards(m):
    sel = [f for f in range(6) if m >> f & 1]
    n = np.arange(4**len(sel))
    a = np.zeros((len(n),6), dtype=np.uint16)
    for k,f in enumerate(sel):
        a[:,faces[f]] |= bits[(n >> (2*k)) & 3,None]
    return a

config = []
for r,O in enumerate(reps):
    for I in triples:
        c = O + I
        eligible = sum(1 << f for f,t in enumerate(faces) if len({c[v] for v in t}) == 3)
        diff = sum(1 << i for i in range(3) if I[(i+1)%3] != I[(i+2)%3])
        base = np.array([cmask(c[w] for w in range(6) if w%3 != v%3)
                         for v in range(6)], dtype=np.uint16)
        config.append((r,eligible,diff,base))

def terminal(g):
    T = np.zeros((5,4096),dtype=np.bool_)
    for r,O in enumerate(reps):
        if g and len(set(O)) < 3:
            continue
        a = np.array([cmask(O[j] for j in range(3) if i != j) for i in range(3)],
                     dtype=np.uint16)
        for b in (bits if g else [0]):
            T[r,pack(a | b)] = True
    return np.packbits(T).tobytes()

zero = {terminal(False), terminal(True)}
one, mixed, constant = set(), set(), set()
per_outer = Counter()
for m in range(64):
    T = np.zeros((9,5,4096),dtype=np.bool_)  # bare child, then active child q=0..7
    for r,eligible,diff,base in config:
        if m & ~eligible:
            continue
        a = base | guards(m)
        out = pack(a[:,:3])
        bare_ok = (pop[a[:,3:]] >= 3).all(axis=1)
        T[0,r,out[bare_ok]] = True
        out = np.unique(out)
        for q in range(8):
            if not (q & ~diff):
                T[1+q,r,out] = True
    rows = [np.packbits(t).tobytes() for t in T]
    one.update((rows[0],rows[8]))
    mixed.update(rows[1:])
    constant.add(rows[1+(m & 7)])
    per_outer[len(set(rows[1:]))] += 1
assert (len(one),len(constant),len(zero|one|constant)) == (124,64,163)
print("distinct exact interfaces: height 0, height 1, any fixed height >=2 with mixed masks, union:",
      len(zero),len(one),len(mixed),len(zero|one|mixed))
print("for each fixed outer mask, number of distinct mixed-height>=2 interfaces / frequency:",
      sorted(per_outer.items()))

# Find a smallest explicit list of seed colorings that certifies all
# 64 supports even when every active face requires all pairs unequal.
F = [(p,i,i+1) for p in (0,1) for i in (2,3,4)]
adj = [set() for _ in range(6)]
for t in F:
    for u,v in combinations(t,2):
        adj[u].add(v)
        adj[v].add(u)
touched = [sum(1 << v for v in range(6) if any(s >> f & 1 and v in t
                                                 for f,t in enumerate(F)))
           for s in range(64)]
witness = {}
for c in product(C,repeat=6):
    bad = sum(1 << v for v in range(6)
              if len({c[w] for w in adj[v]}) < min(3,len(adj[v])))
    rainbow = sum(1 << f for f,t in enumerate(F) if len({c[v] for v in t}) == 3)
    cover = sum(1 << s for s in range(64) if not (s & ~rainbow or bad & ~touched[s]))
    if cover:
        witness.setdefault(cover,c)
A = sorted(a for a in witness if not any(a != b and not (a & ~b) for b in witness))
clauses = [[i for i,a in enumerate(A,1) if a >> s & 1] for s in range(64)]
for k in range(1,len(A)+1):
    bound = CardEnc.atmost(lits=list(range(1,len(A)+1)),bound=k)
    with Solver(bootstrap_with=clauses+bound.clauses) as solver:
        if not solver.solve():
            continue
        model = set(solver.get_model())
        chosen = [a for i,a in enumerate(A,1) if i in model]
    covered = 0
    print("minimum universal seed-template count:", k)
    for a in chosen:
        print("colors (pole,pole,path[0..3]), 64-bit support bitmap:",
              ''.join(map(str,witness[a])), f'{a:016x}')
        covered |= a
    assert covered == (1 << 64)-1
    break
```
