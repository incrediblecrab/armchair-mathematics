```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from math import comb
import numpy as np
import sympy as sp

# Internally bit v denotes column v; printed masks use bit v-1.
def linear_maps(images):
    if len(images) == 16:
        yield bytes(images)
    else:
        for v in range(1, 16):
            if v not in images:
                yield from linear_maps(images + [v ^ w for w in images])

G = list(linear_maps([0]))
assert len(G) == 20160
gid = {g: i for i, g in enumerate(G)}
I = bytes(range(16))
P = np.frombuffer(b"".join(G), dtype=np.uint8).reshape(-1, 16)
inverse_id = np.array([gid[p.tobytes()] for p in np.argsort(P, axis=1).astype(np.uint8)])

def bit_table(points):
    t = [0]
    for v in points:
        t += [a | (1 << v) for a in t]
    return t

def group_table(k):
    t = np.zeros((256, len(G)), dtype=np.uint16)
    for j in range(8):
        t[1 << j : 2 << j] = t[:1 << j] | (np.uint16(1) << P[:, k+j].astype(np.uint16))
    return t

L0, L1 = group_table(0), group_table(8)

# P0 = stabilizer of the coordinate hyperplane. Its normal translation
# subgroup acts only on the 16 points outside the hyperplane.
all_hi = np.arange(65536, dtype=np.uint32)
canon = all_hi.copy()
for v in range(1, 16):
    t = [p ^ v for p in range(16)]
    a, b = [np.array(bit_table(s), dtype=np.uint32) for s in (t[:8], t[8:])]
    canon = np.minimum(canon, a[all_hi & 255] | b[all_hi >> 8])
hi_rep, hi_id, hi_mass = np.unique(canon, return_inverse=True, return_counts=True)
hi_mass = hi_mass.tolist()

def generators(stab):
    gens, maps, seen = [], [], {I}
    for j in stab:
        if G[j] in seen:
            continue
        gens.append(j)
        maps.append(G[j] + bytes(240))
        queue, seen = [I], {I}
        for h in queue:
            for g in maps:
                u = h.translate(g)
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
        if len(seen) == len(stab):
            break
    assert len(seen) == len(stab)
    return gens

@lru_cache(None)
def hi_action(j):
    return hi_id[L0[hi_rep & 255, j] | L1[hi_rep >> 8, j]].tolist()

lo_id = np.full(65536, -1, dtype=np.int32)
undo = np.full(65536, -1, dtype=np.int32)
tables, p_rep, p_mass = [], [], []
for lo in range(0, 65536, 2):
    if lo_id[lo] >= 0:
        continue
    orbit = L0[lo & 255] | L1[lo >> 8]
    vals, first = np.unique(orbit, return_index=True)
    lo_id[vals] = len(tables)
    undo[vals] = inverse_id[first]
    moves = [hi_action(j) for j in generators(np.flatnonzero(orbit == lo).tolist())]
    tab = [-1] * len(hi_rep)
    for i, hi in enumerate(hi_rep):
        if tab[i] >= 0:
            continue
        idx = len(p_rep)
        tab[i] = idx
        queue = [i]
        for s in queue:
            for f in moves:
                u = f[s]
                if tab[u] == -1:
                    tab[u] = idx
                    queue.append(u)
        p_rep.append(lo | (int(hi) << 16))
        p_mass.append(len(vals) * sum(hi_mass[s] for s in queue))
    tables.append(tab)
assert sum(p_mass) == 2**31
lo_id, undo, hi_id = lo_id.tolist(), undo.tolist(), hi_id.tolist()

def parabolic_id(a):
    lo, hi = a & 65535, a >> 16
    j = undo[lo]
    u = int(L0[hi & 255, j] | L1[hi >> 8, j])
    return tables[lo_id[lo]][hi_id[u]]

# One map taking each possible hyperplane to the coordinate hyperplane:
# these are representatives for the 31 cosets P0*g.
cosets = []
for form in range(1, 32):
    pivot = form.bit_length() - 1
    rest = [i for i in range(5) if i != pivot]
    perm = [sum(((v >> i) & 1) << j for j, i in enumerate(rest))
            | (((v & form).bit_count() % 2) << 4) for v in range(32)]
    assert len(set(perm)) == 32
    cosets.append([bit_table(perm[k:k+8]) for k in range(0, 32, 8)])

p_to_g = [-1] * len(p_rep)
reps, masses = [], []
for i, a in enumerate(p_rep):
    if p_to_g[i] >= 0:
        continue
    chunks = [(a >> k) & 255 for k in (0, 8, 16, 24)]
    ids = {parabolic_id(t[0][chunks[0]] | t[1][chunks[1]] |
                        t[2][chunks[2]] | t[3][chunks[3]]) for t in cosets}
    assert i in ids and all(p_to_g[j] == -1 for j in ids)
    for j in ids:
        p_to_g[j] = len(reps)
    reps.append(a)
    masses.append(sum(p_mass[j] for j in ids))

order = sorted(range(len(reps)), key=lambda i: (reps[i].bit_count(), reps[i]))
renumber = {old: new for new, old in enumerate(order)}
p_to_g = [renumber[i] for i in p_to_g]
A, mass = [reps[i] for i in order], [masses[i] for i in order]
N = [a.bit_count() for a in A]
level = [N.index(n) for n in range(32)] + [len(A)]
assert all(sum(mass[level[n]:level[n+1]]) == comb(31, n) for n in range(32))
assert all((31*30*28*24*16) % w == 0 for w in mass)
print("GL orbits:", len(A), "by n:", [level[n+1]-level[n] for n in range(32)],
      "all cardinality masses verified", flush=True)

def orbit_id(a):
    return p_to_g[parabolic_id(a)]

def bits(a):
    while a:
        b = a & -a
        yield b
        a ^= b

def rank(a):
    basis = {}
    for b in bits(a):
        v = b.bit_length() - 1
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    return len(basis)

R = [rank(a) for a in A]
Q = [n-r for n, r in zip(N, R)]
cyclic = np.zeros(len(A), dtype=bool)
H, gamma = [], []
z = sp.Symbol("z")

def gamma_vector(h):
    L = len(h)-1
    rem, g = list(h), []
    for j in range(L//2 + 1):
        c = rem[j]
        g.append(c)
        for k in range(L-2*j+1):
            rem[j+k] -= c * comb(L-2*j, k)
    assert not any(rem) and g[0] > 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

@lru_cache(None)
def sturm(g):
    if len(g) == 1:
        return ()
    poly = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ)
    records = []
    for f, m in poly.sqf_list()[1]:
        a, b = f, f.diff()
        chain = [a, b]
        while b.degree() > 0:
            # Positive leading coefficient in the divisor makes prem
            # a positive multiple of the rational Euclidean remainder.
            r = -a.prem(b if b.LC() > 0 else -b)
            assert not r.is_zero
            a, b = b, r.primitive()[1]
            chain.append(b)
        left = variations([int(p.LC()) * (-1)**p.degree() for p in chain])
        right = variations([int(p.nth(0)) for p in chain])
        records.append((f.degree(), m, left, right))
    return tuple(records)

deficits, repeated, degree_drops = [], [], []
root_counts = Counter()
for n in range(32):
    start, end = level[n:n+2]
    Z = np.zeros((end-start, end), dtype=np.int64)
    for i in range(start, end):
        a, q = A[i], Q[i]
        dels = Counter(orbit_id(a ^ b) for b in bits(a))
        row = Z[i-start]
        row[i] = 1
        if n:
            for j, m in dels.items():
                row[:start] += m * prev[j-level[n-1]]
            denominators = n - np.asarray(N[:start])
            assert not np.any(row[:start] % denominators)
            row[:start] //= denominators
        assert all(int(row[level[k]:level[k+1]].sum()) == comb(n, k) for k in range(n+1))

        coloops = [j for j in dels if R[j] < R[i]]
        cyclic[i] = not coloops
        if coloops:
            h = H[coloops[0]]
            assert all(H[j] == h for j in coloops)
        elif not n:
            h = (1,)
        else:
            # Apply the cyclic-subset recurrence after multiplying by 1-x.
            diff = [0]*(q+2)
            diff[q], diff[q+1] = (-1)**q, -(-1)**q
            for j in np.flatnonzero(cyclic[:start] & (row[:start] != 0)):
                d = q-Q[j]
                assert d > 0
                w = -((-1)**d) * int(row[j])
                for k, c in enumerate(H[j]):
                    u = w*c
                    diff[k] += u
                    diff[k+d+1] -= u
            coeff = list(accumulate(diff))
            assert coeff[q:] == [0, 0]
            h = tuple(coeff[:q])
            # Independent check of |mu| via spanning sets of the dual:
            # their complements are exactly the independent primal sets.
            assert h[0] == sum(((-1)**(R[i]-N[j]))*int(row[j])
                               for j in range(start) if Q[j] == 0 and row[j])
        assert len(h) == max(1, q) and h == h[::-1]
        H.append(h)
        g = gamma_vector(h)
        gamma.append(g)
        cert = sturm(g)
        L, d = len(h)-1, len(g)-1
        minus_one = L-2*d
        count = minus_one + 2*sum(m*(vl-vr) for _, m, vl, vr in cert)
        if count != L:
            deficits.append(i)
            print("DEFICIT pending independent inversion", hex(a >> 1), h, g, cert, flush=True)
        if minus_one > 1 or any(m > 1 for _, m, _, _ in cert):
            repeated.append(i)
        if d != L//2:
            degree_drops.append(i)
        root_counts[q] += count
    prev = Z

assert H[orbit_id(sum(1 << v for v in range(1, 7)))] == (6, 18, 6)
print("cyclic orbits:", int(cyclic.sum()), "distinct H:", len(set(H)),
      "distinct gamma:", len(set(gamma)), "dual rank range:", (min(Q), max(Q)))
print("deficits:", len(deficits), "repeated-root orbits:", len(repeated),
      "gamma degree drops:", len(degree_drops))
print("total certified negative H roots across orbit representatives:", sum(root_counts.values()))
for n in (15, 23, 31):
    i = level[n]
    print("sample: mask (bit v-1), n, primal rank, dual rank, orbit size, ascending gamma,",
          "squarefree factors (degree,multiplicity,V(-inf),V(0)):",
          hex(A[i] >> 1), n, R[i], Q[i], mass[i], gamma[i], sturm(gamma[i]))
```
