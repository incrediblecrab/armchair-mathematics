```python
from itertools import combinations
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

def edge(s):
    return (1 << int(s[0])) | (1 << int(s[1]))

fixed = list(map(edge, "16 01 23 45 24 12 02 13 34 26".split())) + [23]
extras = "03 14 25 35 46 56".split()
W = np.zeros((3, 32), dtype=np.int64)
for s in range(16):
    if s & (s << 1):
        continue
    d = 31 ^ s
    for u in range(32):
        if not (u & ~d):
            W[s.bit_count(), u] += (-1)**((d ^ u).bit_count())
assert np.array_equal(W[:, :16], -W[:, 16:])

def zeta(a, n, union=False):
    for k in range(n):
        h = 1 << k
        b = a.reshape(-1, 2*h)
        if union:
            b[:, h:] |= b[:, :h]
        else:
            b[:, h:] += b[:, :h]
    return a

def indices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits ^= b

def bits_of(row):
    return int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")

def instance(pair):
    cols = fixed + list(map(edge, pair))
    n = len(cols)
    E = (1 << n)-1
    masks = np.arange(E+1)
    sizes = np.array([s.bit_count() for s in range(E+1)])
    rk = np.zeros(E+1, dtype=int)
    echelon = [(0,)*7]
    for s in range(1, E+1):
        b = s & -s
        prev = echelon[s ^ b]
        x = cols[b.bit_length()-1]
        while x and prev[x.bit_length()-1]:
            x ^= prev[x.bit_length()-1]
        if x:
            k = x.bit_length()-1
            prev = prev[:k] + (x,) + prev[k+1:]
        echelon.append(prev)
        rk[s] = rk[s ^ b] + bool(x)
    assert rk[E] == 6
    cl = np.zeros(E+1, dtype=int)
    for k in range(n):
        cl |= (rk[masks | (1 << k)] == rk).astype(int) << k
    flat = (cl == masks)
    req = zeta(np.where((rk == sizes) & (rk <= 4), cl, 0), n, True)
    blocks = masks[(masks != E) & (rk >= 5) & ((req & ~masks) == 0)]
    bases = masks[(sizes == 5) & (rk == 5)]
    orig = masks[flat & (rk == 5)]

    # flags[d,S] counts chains of lower flats in S with rank set d.
    flags = np.ones((16, E+1), dtype=np.int64)
    for d in range(1, 16):
        j = d.bit_length()
        flags[d] = zeta(flags[d ^ (1 << (j-1))] * (flat & (rk == j)), n)
    w = W[:, 16:] @ flags
    offset = -w[:, E]
    binary = offset + w[:, orig].sum(axis=1)
    assert binary[0] == sum((-1)**int(k) for k in sizes[rk == 6])

    def matrix(h):
        return (bases[:, None] & h) == bases[:, None]
    assert np.all(matrix(orig).sum(axis=1) == 1)
    raw = len(blocks)
    profiles = set(map(bits_of, matrix(blocks)))
    allowed = (1 << raw)-1
    # If row support r is contained in s, the two equality constraints
    # and nonnegativity force every variable in s\r to zero, even in the LP.
    while True:
        rows = sorted(profiles, key=int.bit_count)
        assert rows[0]
        ban = 0
        for i, r in enumerate(rows):
            for s in rows[i+1:]:
                if r & s == r:
                    ban |= s ^ r
        if not ban:
            break
        allowed &= ~ban
        profiles = {r & ~ban for r in rows}
    blocks = blocks[list(indices(allowed))]
    M = np.unique(matrix(blocks), axis=0).astype(np.int64)
    assert set(orig) <= set(blocks)
    return blocks, M, w[:, blocks], offset, binary, len(bases), raw

def exact_max(M, w, offset, weights):
    v = np.array(weights, dtype=np.int64)
    costs = v @ w
    c0 = int(v @ offset)
    res = linprog(-costs, A_eq=csr_matrix(M), b_eq=np.ones(len(M)),
                  bounds=(0, None), method="highs-ds")
    assert res.success, res.message
    for cap in (100, 10000, 1000000):
        def rational_vector(a):
            f = [Fraction(float(t)).limit_denominator(cap) for t in a]
            den = lcm(*(x.denominator for x in f))
            return np.array([int(x*den) for x in f], dtype=object), den
        x, dx = rational_vector(res.x)
        y, dy = rational_vector(-res.eqlin.marginals)
        if (min(x) >= 0 and np.all(M @ x == dx)
                and np.all(M.T @ y >= costs.astype(object)*dy)
                and int(costs @ x)*dy == sum(y)*dx):
            value = c0 + Fraction(sum(y), dy)
            gamma = tuple(Fraction(int(a), dx)+int(b) for a,b in zip(w @ x, offset))
            return value, gamma, dx == 1
    raise ArithmeticError("LP optimum not certified exactly")

def enumerate_covers(M, blocks, w, offset, budget=60000):
    rows = list(map(bits_of, M))
    covered = list(map(bits_of, M.T))
    conflicts = []
    for c in covered:
        z = 0
        for i in indices(c):
            z |= rows[i]
        conflicts.append(z)
    vectors = [tuple(map(int, col)) for col in w.T]
    nodes = count = 0
    triples = set()
    bad = None
    def visit(todo, avail, A, B, C, chosen):
        nonlocal nodes, count, bad
        if nodes >= budget or bad is not None:
            return
        nodes += 1
        if not todo:
            count += 1
            triples.add((A,B,C))
            if B*B < 4*A*C:
                bad = ([int(blocks[i]) for i in indices(chosen)], (A,B,C))
            return
        best = None
        for i in indices(todo):
            choices = rows[i] & avail
            if not choices:
                return
            k = choices.bit_count()
            if best is None or k < best:
                best, branch = k, choices
                if k == 1:
                    break
        for j in indices(branch):
            a,b,c = vectors[j]
            visit(todo ^ covered[j], avail & ~conflicts[j], A+a, B+b, C+c, chosen | (1 << j))
    visit((1 << len(rows))-1, (1 << len(blocks))-1, *map(int, offset), 0)
    return nodes < budget, count, triples, bad

all_triples = set()
all_complete = True
total = 0
maxima = []
print("pair | bases raw-blocks retained-blocks rows | binary gamma | exact LP max(81A-9B+C), integral optimizer | complete covers distinct-triples min-disc", flush=True)
for pair in combinations(extras, 2):
    H, M, w, offset, binary, nb, raw = instance(pair)
    opt, witness, integral = exact_max(M, w, offset, (81,-9,1))
    maxima.append((opt, pair, witness))
    if opt >= 0:
        q = Fraction(int(binary[1]), 2*int(binary[2]))
        p,d = q.numerator,q.denominator
        print("secondary cut", pair, q, exact_max(M,w,offset,(d*d,-p*d,p*p))[0], flush=True)
    complete, count, triples, bad = enumerate_covers(M,H,w,offset)
    discs = [b*b-4*a*c for a,b,c in triples]
    print("/".join(pair), "|", nb, raw, len(H), len(M), "|", tuple(map(int,binary)),
          "|", str(opt), integral, "|", complete, count, len(triples), min(discs,default=None), flush=True)
    if bad:
        print("COUNTEREXAMPLE hyperplane masks, gamma", pair, bad, flush=True)
        break
    if not complete:
        print("exact lower bounds A,C", pair, -exact_max(M,w,offset,(-1,0,0))[0],
              -exact_max(M,w,offset,(0,0,-1))[0], flush=True)
    else:
        assert triples and all(min(t)>0 for t in triples)
        if integral:
            assert witness in triples
    all_complete &= complete
    total += count
    all_triples.update(triples)
else:
    print("largest exact LP value, pair, gamma:", max(maxima))
    print("enumeration complete, total labelled seed-cover pairs, distinct gamma:",
          all_complete, total, len(all_triples))
    if all_triples:
        print("discriminant extrema with gamma:",
              *[f((b*b-4*a*c,(a,b,c)) for a,b,c in all_triples) for f in (min,max)])
```
