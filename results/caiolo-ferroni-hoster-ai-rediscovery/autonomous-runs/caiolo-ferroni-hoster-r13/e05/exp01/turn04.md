```python
from collections import Counter
import sympy as sp

# Independent checkpoint: use actual binary vectors for the three matched
# rank-eight triples, and invert the defining kernel on their flats.
def span(basis):
    out = {0}
    for v in basis:
        out |= {w ^ v for w in out}
    return frozenset(out)

def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)

def example(e):
    bases = [[], [], []]
    j = 0
    for mask, count in [(7, 2+e), (3, 2-e), (5, 2-e), (6, 2-e)]:
        for _ in range(count):
            for i in range(3):
                if mask & (1 << i):
                    bases[i].append(1 << j)
            j += 1
    for _ in range(e):
        a, b = 1 << j, 2 << j
        for basis, v in zip(bases, (a, b, a ^ b)):
            basis.append(v)
        j += 2
    assert j == 8
    return tuple(map(span, bases))

def logdim(U):
    assert len(U) == 1 << (len(U).bit_length()-1)
    return len(U).bit_length()-1

def key(n, U):
    A, B, C = U
    return (n, tuple(sorted((logdim(V), logdim(Y & Z))
                            for V,Y,Z in [(A,B,C),(B,C,A),(C,A,B)])),
            logdim(A & B & C), rank(A | B | C))

# These dimensions determine the three-subspace block multiplicities.
# No formula for how those multiplicities change on a hyperplane is used.
hyper = {}
flat = {}
def collect(n, U):
    k = key(n, U)
    if k in hyper:
        return k
    survivors = set(range(1 << n)).difference(*U)
    flat[k] = rank(survivors) == n
    row = Counter()
    for a in range(1, 1 << n):
        p = a & -a
        def restrict(V):
            return frozenset((v & (p-1)) | ((v >> 1) & -p)
                             for v in V if not ((v & a).bit_count() & 1))
        row[collect(n-1, tuple(map(restrict, U)))] += 1
    hyper[k] = row
    return k

tops = [collect(8, example(e)) for e in range(3)]
keys = sorted(hyper)
sub = {}
for t in keys:
    n = t[0]
    row = Counter()
    for h, m in hyper[t].items():
        for s, v in sub[h].items():
            row[s] += m*v
    for s, v in row.items():
        row[s], rem = divmod(v, (1 << (n-s[0]))-1)
        assert not rem
    row[t] = 1
    sub[t] = row

# Z[t][s] counts flats of type s in a fixed flat of type t.
# Summing an incidence function over its lower endpoint gives this
# compressed matrix representation (with the upper endpoint stored first).
Z = {t: {s:v for s,v in sub[t].items() if flat[s]} for t in keys if flat[t]}
bottom = next(t for t in Z if t[0] == 0)
M, H = {}, {}
for t, row in Z.items():
    mu = Counter({t: 1})
    for w, v in row.items():
        if w != t:
            for s, b in M[w].items():
                mu[s] -= v*b
    M[t] = mu
    if t == bottom:
        H[t] = (1,)
        continue
    h = [0]*t[0]
    # K_st = (-1)^d sum_w x^(rk(w)-rk(s)) M_sw Z_wt.
    K = {s: [0]*(t[0]-s[0]+1) for s in row if s != t}
    for w, v in row.items():
        for s, b in M[w].items():
            if s != t:
                K[s][w[0]-s[0]] += (-1)**(t[0]-s[0])*b*v
    for s, p in K.items():
        assert sum(p) == 0
        # Synthetic division by x-1, then H * bar(K) = -I.
        q = 0
        for j in range(len(p)-2, -1, -1):
            q += p[j+1]
            for i, v in enumerate(H[s]):
                h[i+j] += v*q
    H[t] = tuple(h)

x = sp.Symbol("x")
for e,t in enumerate(tops):
    f = sp.Poly.from_list(H[t][::-1], x)
    sq = f.sqf_part()
    seq = sq.sturm()
    def variations(vals):
        vals = [v > 0 for v in map(int, vals) if v]
        return sum(a != b for a,b in zip(vals, vals[1:]))
    vm = variations(p.LC()*(-1)**p.degree() for p in seq)
    v0 = variations(sp.sign(p.eval(0)) for p in seq)
    # Use signs before integer conversion: Sturm coefficients are rational.
    vm = variations(sp.sign(p.LC())*(-1)**p.degree() for p in seq)
    assert f.eval(0) == M[t][bottom] and sq.degree() == vm-v0 == 7
    print("triple intersection", t[2], "special planes", e,
          "flat counts", tuple(sum(v for s,v in Z[t].items() if s[0]==j)
                               for j in range(9)),
          "kernel H ascending", H[t], "Sturm", (sq.degree(),vm,v0), flush=True)
```
