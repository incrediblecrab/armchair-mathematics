```python
import itertools
import math
import shutil
import subprocess
from fractions import Fraction

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# V is the even-weight subspace of F_2^9; Q(v) = wt(v)/2 mod 2.
# The standard nine-frame consists of the complements of the singletons.
bits = np.arange(9)
masks = np.arange(512, dtype=np.uint16)
wt = np.array([i.bit_count() for i in range(512)], dtype=np.uint16)
V = masks[wt % 2 == 0]
base = np.array([511 ^ (1 << i) for i in range(9)], dtype=np.uint16)
assert len(V) == 256 and np.count_nonzero(wt[V] % 4 == 0) == 136

def extend(cols):
    cols = np.asarray(cols, dtype=np.uint16)
    t = np.zeros((*cols.shape[:-1], 512), dtype=np.uint16)
    for i in range(9):
        n = 1 << i
        t[..., n:2*n] = t[..., :n] ^ cols[..., i, None]
    return t

def symmetry(r):
    assert wt[r] % 4 == 2
    return masks ^ ((wt[masks & r] % 2) * r)

hg = [np.array([1, 2, 0, 3, 4, 5, 6, 7, 8]), np.roll(bits, -1)]
gens = [extend(base[p]) for p in hg] + [symmetry(63)[symmetry(3)]]
# A9 and a product of two orthogonal symmetries lie in Omega.
frames = [base]
frame_id = {np.sort(base).tobytes(): 0}
for f in frames:
    for s in gens:
        y = s[f]
        key = np.sort(y).tobytes()
        if key not in frame_id:
            frame_id[key] = len(frames)
            frames.append(y)
F = np.array(frames)
n = len(F)
H = math.factorial(9) // 2
G = 2**12 * (2**4 - 1) * math.prod(2**(2*i) - 1 for i in (1, 2, 3))
assert n == 960 and n * H == G
print("degree, stabilizer order, group order:", n, H, G, flush=True)

T = extend(F)
rows = np.arange(n)[:, None]
Ti = np.zeros_like(T)
Ti[rows, T[:, V]] = V
assert np.all(Ti[rows, T[:, V]] == V)
digit = np.full(512, 255, dtype=np.uint8)
digit[base] = bits

def frame_ids(X):
    return np.fromiter((frame_id[r.tobytes()] for r in np.sort(X, axis=1)),
                       dtype=np.int32, count=len(X))

# Enumerate H-conjugacy classes in each double coset H t H.
P = np.array(list(itertools.permutations(range(9))), dtype=np.uint8)
odd = np.zeros(len(P), dtype=bool)
for j in range(9):
    for i in range(j):
        odd ^= P[:, i] > P[:, j]
P = P[~odd]
assert len(P) == H
weights = np.array([16**i for i in range(8, -1, -1)], dtype=np.uint64)
keys = P.astype(np.uint64) @ weights

def perm_ids(p):
    z = p.astype(np.uint64) @ weights
    a = np.searchsorted(keys, z)
    assert np.all(a < H) and np.array_equal(keys[a], z)
    return a

moves = [frame_ids(s[F]) for s in gens[:2]]
owner = np.full(n, -1, dtype=int)
trans = np.zeros((n, 9), dtype=np.uint8)
anchors, tables, masses, representatives = [], [], [], []
offset = 0

def sp(p):
    return Permutation([int(i) for i in p])

for f0 in range(n):
    if owner[f0] >= 0:
        continue
    oid = len(anchors)
    anchors.append(f0)
    owner[f0] = oid
    trans[f0] = bits
    orbit = [f0]
    for j in orbit:
        for p, move in zip(hg, moves):
            k = move[j]
            if owner[k] < 0:
                owner[k] = oid
                trans[k] = p[trans[j]]
                orbit.append(k)

    target = H // len(orbit)
    kg = []
    K = PermutationGroup([sp(bits)])
    for j in orbit:
        for p, move in zip(hg, moves):
            k = np.argsort(trans[move[j]])[p[trans[j]]]
            if not K.contains(sp(k)):
                kg.append(k)
                K = PermutationGroup([sp(v) for v in kg])
        if K.order() == target:
            break
    assert len(orbit) * K.order() == H

    edges = []
    for k in kg:
        u = digit[Ti[f0, extend(base[k])[F[f0]]]]
        assert np.all(u < 9)
        edges.append(perm_ids(u[P[:, np.argsort(k)]]))
    a = np.tile(np.arange(H, dtype=np.int32), len(edges))
    b = np.concatenate(edges)
    graph = coo_matrix((np.ones(len(a), dtype=bool), (a, b)), shape=(H, H)).tocsr()
    nc, lbl = connected_components(graph, directed=False)
    _, first = np.unique(lbl, return_index=True)
    tables.append(offset + lbl)
    masses.append(len(orbit) * np.bincount(lbl))
    representatives.append(F[f0][P[first]])
    offset += nc
    print("H-suborbit, H-classes above it:", len(orbit), nc, flush=True)

tables = np.array(tables)
mass = np.concatenate(masses)
rep = np.concatenate(representatives)
af = np.array(anchors)[owner]
invtrans = extend(base[np.argsort(trans, axis=1)])
assert int(mass.sum()) == G

def hclasses(X):
    j = frame_ids(X)
    # Bring X(base) back to its suborbit anchor, conjugating X by trans[j].
    y = invtrans[j[:, None], np.take_along_axis(X, trans[j], axis=1)]
    p = digit[Ti[af[j, None], y]]
    assert np.all(p < 9)
    return tables[owner[j], perm_ids(p)]

assert np.array_equal(hclasses(rep), np.arange(len(rep)))

# Also read fixed points in four other small actions of this same simple group.
sing = V[(V != 0) & (wt[V] % 4 == 0)]
nonsing = V[wt[V] % 4 == 2]

def planes(points):
    pts = set(map(int, points))
    return np.array(sorted((a, b, a ^ b) for a in pts for b in pts
                           if a < b < (a ^ b) and (a ^ b) in pts), dtype=np.uint16)

minus_planes = planes(nonsing)
sing_planes = planes(sing)
degrees = (960, len(nonsing), len(sing), len(minus_planes), len(sing_planes))
assert degrees == (960, 120, 135, 1120, 1575)
sortedF = np.sort(F, axis=1)

def fixed_sets(x, sets, sorted_sets):
    return int(np.count_nonzero(np.all(np.sort(x[sets], axis=1) == sorted_sets, axis=1)))

# t_f are a transversal for G/H. The H-classes of t_f^-1 x t_f
# therefore exhaust the G-class of x, without sampling.
gclass = np.full(len(rep), -1, dtype=int)
records, product_edges = [], []
for i in range(len(rep)):
    if gclass[i] >= 0:
        continue
    x = extend(rep[i])
    Y = Ti[rows, x[F]]
    ids, counts = np.unique(hclasses(Y), return_counts=True)
    assert i in ids and np.all(gclass[ids] == -1)
    gclass[ids] = len(records)
    size = int(mass[ids].sum())
    assert H % int(mass[i]) == 0
    centralizer = (H // int(mass[i])) * int(counts[ids == i][0])
    assert size * centralizer == G
    fix = (fixed_sets(x, F, sortedF),
           int(np.count_nonzero(x[nonsing] == nonsing)),
           int(np.count_nonzero(x[sing] == sing)),
           fixed_sets(x, minus_planes, minus_planes),
           fixed_sets(x, sing_planes, sing_planes))
    y, order = x[base], 1
    while not np.array_equal(y, base):
        y = x[y]
        order += 1
        assert order <= 100
    records.append((rep[i], order, centralizer, size, fix))
    # A normal subgroup containing x also contains every x(t_f^-1 x t_f).
    product_edges.append(np.unique(hclasses(x[Y])))

assert np.all(gclass >= 0)
assert sum(G // c for _, _, c, _, _ in records) == G
for j in range(len(degrees)):
    assert sum(size * fix[j] for _, _, _, size, fix in records) == G

edges = [set(map(int, gclass[e])) for e in product_edges]
normal_lower = []
for k, (_, order, _, _, _) in enumerate(records):
    if order == 1:
        continue
    seen, todo = {k}, [k]
    for z in todo:
        for v in edges[z] - seen:
            seen.add(v)
            todo.append(v)
    normal_lower.append(sum(records[v][3] for v in seen))
print("normal-closure lower bound for every nonidentity class:", min(normal_lower),
      "; half group order:", G // 2,
      "; computational simplicity check:", min(normal_lower) > G // 2)

print("CLASS TABLE: ID | images of the nine standard frame vectors (3 hex digits each)"
      " | element order | centralizer | fixes in degrees", degrees)
for k, (v, o, c, size, fix) in enumerate(records, 1):
    print(k, "".join(f"{int(a):03x}" for a in v), o, c, *fix)
print("class-size sum:", sum(r[3] for r in records))
for j, d in enumerate(degrees):
    zeros = [(k, r[2]) for k, r in enumerate(records, 1) if r[4][j] == 0]
    D = sum(G // c for _, c in zeros)
    print("RESULT degree", d, "D", D, "delta", Fraction(D, G),
          "325D-89|G|", 325*D-89*G, "zero (ID,centralizer)", zeros)

# Arithmetic control from the supplied cyclic-class certificate, not a new
# enumeration of the Tits group unless the offline GAP catalogue is available.
GT = 17971200
terms = [GT // b * sum(math.gcd(k, a) == 1 for k in range(1, a+1))
         for a, b in ((5, 200), (10, 40), (13, 78))]
assert 325 * sum(terms) == 89 * GT
print("Tits supplied-data control:", terms, sum(terms), Fraction(sum(terms), GT), flush=True)

gap = shutil.which("gap")
if gap:
    pairs = [[int(d), G] for d in degrees] + [[2925, GT]]
    script = f'''
if LoadPackage("primgrp") = true then
  for pair in {pairs} do
    for i in [1..NrPrimitiveGroups(pair[1])] do
      g := PrimitiveGroup(pair[1],i);
      if Size(g) = pair[2] then
        Print("CATALOGUE ",pair[1]," ",i," simple=",IsSimpleGroup(g),"\\n");
        if pair[1] = 2925 and IsSimpleGroup(g) then
          cc := ConjugacyClasses(g);
          cs := List(cc,t->Size(Centralizer(g,Representative(t))));
          zz := Filtered([1..Length(cc)],k->NrMovedPoints(Representative(cc[k]))=2925);
          Print("TITS DIRECT sum=",Sum(cs,c->Size(g)/c)," zeros=",zz,
                " centralizers=",cs{{zz}}," D=",Sum(zz,k->Size(g)/cs[k]),"\\n");
        fi;
      fi;
    od;
  od;
fi;
QUIT;
'''
    try:
        proc = subprocess.run([gap, "-q", "-b"], input=script, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=75)
        print(proc.stdout, "GAP exit:", proc.returncode)
    except subprocess.TimeoutExpired as e:
        print("GAP catalogue/control timed out:", e.stdout)
else:
    print("No offline GAP executable; numeric PrimGrp catalogue indices not verified.")
```
