```python
from collections import Counter
from fractions import Fraction as Q
from math import gcd, lcm, prod
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

# Verify the weights independently: enumerate conjugators in M24, without
# assuming that a cycle shape is one class or that paired classes are powers.
I = tuple(range(24))
full = (1 << 24) - 1
words = []
C = [0]
for j in range(12):
    w = 0xAE3 << j
    w |= (w.bit_count() & 1) << 23
    words.append(w)
    C += [v ^ w for v in C]
octad = next(w for w in C if w.bit_count() == 8 and w < 1 << 23)
V, coord = {0, full ^ octad}, []
for w in C:
    if not w & octad and w not in V:
        coord.append(w)
        V |= {v ^ w for v in V}
labels = {i: sum(((w >> i) & 1) << j for j,w in enumerate(coord))
          for i in I if not (octad >> i) & 1}
back = {v:i for i,v in labels.items()}
gens = [tuple(range(1,23)) + (0,23)]
gens += [tuple(back[labels[i] ^ (1 << j)] if i in labels else i for i in I)
         for j in range(4)]
G = PermutationGroup([Permutation(list(p)) for p in gens])
M = int(G.order())
assert M == 244823040

def cycles(p):
    cs, seen = [], set()
    for i in I:
        if i not in seen:
            c = []
            while i not in seen:
                seen.add(i)
                c.append(i)
                i = p[i]
            cs.append(c)
    return cs

def shape(p):
    return tuple(sorted(map(len, cycles(p))))

def power(cs, a):
    q = list(I)
    for c in cs:
        for j,i in enumerate(c):
            q[i] = c[(j+a) % len(c)]
    return tuple(q)

# Fixed-frame histograms from the lattice calculation (F, multiplicity).
rows = [
 ((1,)*24, [(1783,1288),(32535,759),(8292375,1)]),
 ((1,)*8+(2,)*8, [(135,1),(207,56),(231,7),(375,56),(1783,7),(32535,1)]),
 ((2,)*12, [(51,32),(207,15),(231,15),(1783,1),(4095,1)]),
 ((1,)*6+(3,)*6, [(19,10),(27,6),(117,15),(1701,1)]),
 ((3,)*8, [(7,7),(135,1)]),
 ((2,)*4+(4,)*4, [(7,1),(11,6),(15,1),(51,6),(207,1),(231,1)]),
 ((1,)*4+(2,)*2+(4,)*4, [(3,1),(7,2),(11,1),(15,8),(51,2),(207,1),(375,1)]),
 ((4,)*6, [(11,3),(15,3),(51,1),(63,1)]),
 ((1,)*4+(5,)*4, [(3,3),(5,4),(75,1)]),
 ((1,1,2,2,3,3,6,6), [(3,2),(9,3),(15,1),(19,1),(117,1)]),
 ((6,)*4, [(3,2),(7,1),(15,1)]),
 ((1,1,1,7,7,7), [(6,3),(14,1)]),
 ((1,1,2,4,8,8), [(1,1),(15,1)]),
 ((2,2,10,10), [(1,2),(3,1),(15,1)]),
 ((1,1,11,11), [(1,1),(3,1)]),
 ((2,4,6,12), [(1,1),(3,1),(9,1),(15,1)]),
 ((12,12), [(3,1)]),
 ((1,2,7,14), [(2,1),(6,1)]),
 ((1,3,5,15), [(2,1),(6,1)]),
 ((3,21), [(2,1)]),
 ((1,23), [(1,1)])]

reps = {}
def record(p):
    cs = cycles(p)
    s = shape(p)
    if s in reps:
        return
    reps[s] = p
    n = lcm(*s)
    for a in range(2,n+1):
        if n % a == 0:
            q = power(cs,a)
            reps.setdefault(shape(q),q)
rng, p = Random(2424), I
record(p)
for _ in range(100000):
    g = rng.choice(gens)
    p = tuple(g[i] for i in p)
    record(p)
    if len(reps) == len(rows):
        break
assert set(reps) == {s for s,_ in rows}

def class_data(p):
    if p == I:
        return M, 1
    cs = sorted(cycles(p), key=len, reverse=True)
    order = lcm(*map(len,cs))
    lens = {i:len(c) for c in cs for i in c}
    pred = {p[i]:i for i in I}
    domain = [i for c in cs for i in c]
    base, sg = G.schreier_sims_incremental(base=domain[:10])
    strong = [tuple(t.array_form) for t in sg if not t.is_Identity]
    trans, prev = [], set()
    for b in base:
        if not strong:
            break
        # A transversal fixing all preceding base points.
        tr = {b:I}
        todo = [b]
        while todo:
            d = todo.pop()
            v = tr[d]
            for t in strong:
                if t[d] not in tr:
                    tr[t[d]] = tuple(t[i] for i in v)
                    todo.append(t[d])
        trans.append((b, pred[b] if pred[b] in prev else None, tr))
        prev.add(b)
        strong = [t for t in strong if t[b] == b]
    assert not strong and prod(len(tr) for _,_,tr in trans) == M

    def transport(q, first_only):
        def visit(j,v):
            if j == len(trans):
                return int(all(v[p[i]] == q[v[i]] for i in I))
            b, predecessor, tr = trans[j]
            want = q[v[predecessor]] if predecessor is not None else -1
            total = 0
            for d,t in tr.items():
                dest = v[d]
                if lens[dest] != lens[b] or (want >= 0 and dest != want):
                    continue
                total += visit(j+1,tuple(v[i] for i in t))
                if first_only and total:
                    break
            return total
        return visit(0,I)

    z = transport(p,False)
    units = [a for a in range(1,order) if gcd(a,order)==1]
    normalizing = 1 + sum(transport(power(cs,a),True) for a in units if a != 1)
    assert len(units) % normalizing == 0
    return z, len(units)//normalizing

mass = delta = short = Q(0)
nclasses = 0
short_shapes = {(12,12),(1,2,7,14),(1,3,5,15),(3,21)}
for s,hist in rows:
    z,k = class_data(reps[s])
    weight = Q(k,z)
    mass += weight
    nclasses += k
    avg = sum(Q(t*(f-1),f) for f,t in hist)/sum(t for _,t in hist)
    delta += weight*avg
    if s in short_shapes:
        short += weight*avg
        print("short certificate:",s,"centralizer",z,"classes",k,
              "conditional mean",avg,"contribution",weight*avg)
assert mass == 1
print("M24 classes accounted for:",nclasses,"mass:",mass)
print("four-row lower bound:",short,"margin:",short-Q(89,325))
print("full delta:",delta,"margin:",delta-Q(89,325),
      "derangements:",8292375*2048*M*delta)
```
