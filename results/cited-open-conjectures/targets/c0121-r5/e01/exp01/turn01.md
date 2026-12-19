```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from fractions import Fraction

E = [(0, 0, 0, 0)] + [tuple(int(i == j) for i in range(4)) for j in range(4)] + [(0, 0, 0, 0)]
one = {E[0]: 1}
edges = list(combinations(range(7), 2))
diags = [(a, b) for a, b in edges if 1 < b-a < 6]

def crosses(d, e):
    a, b = d
    c, h = e
    return a < c < b < h or c < a < h < b

def mul(P, Q):
    R = defaultdict(int)
    for (a, b, c, d), p in P.items():
        for (i, j, k, l), q in Q.items():
            R[a+i, b+j, c+k, d+l] += p*q
    return dict(R)

# Fan coordinates (u,z,v,w), Lemma 5.1; E[i] is the exponent of x_i.
fan = {}
for a, b in diags:
    if a == 0:
        fan[a, b] = {E[b-1]: 1}
    else:
        fan[a, b] = Counter(tuple(E[a-1][j] + E[b-1][j] - E[i-1][j] - E[i][j]
                                  for j in range(4)) for i in range(a, b))

# Independent expansion in (u,y,v,w), using only Ptolemy and boundary edges.
seed = [(0, 2), (2, 4), (0, 4), (0, 5)]
flip = {d: one for d in edges if d not in diags}
flip.update({d: {E[i+1]: 1} for i, d in enumerate(seed)})
while len(flip) < len(edges):
    before = len(flip)
    for d in diags:
        if d in flip:
            continue
        for j, s in enumerate(seed):
            if not crosses(d, s):
                continue
            a, b, c, h = sorted(d+s)
            sides = [(a,b), (c,h), (a,h), (b,c)]
            if not all(t in flip for t in sides):
                continue
            A, B, C, D = (flip[t] for t in sides)
            N = Counter(mul(A, B))
            N.update(mul(C, D))
            flip[d] = {tuple(t[i] - int(i == j) for i in range(4)): n for t,n in N.items()}
            break
    assert len(flip) > before

def quotient(F, k):
    # At fixed w-exponent and total u,v-degree, index terms by u-exponent.
    lines = defaultdict(dict)
    for (a, b, h), n in F.items():
        lines[a+b, h][a] = n
    H = {}
    B = [comb(k, j) for j in range(k+1)]
    for (D, h), line in lines.items():
        lo, hi = min(line), max(line)
        r = [line.get(a, 0) for a in range(lo, hi+1)]
        for t in range(len(r)-k):
            n = r[t]
            if n:
                a = lo+t
                H[a, D-k-a, h] = n
                for j, b in enumerate(B):
                    r[t+j] -= n*b
        assert not any(r), ("inexact division", k, line, r)
    return H

products = Counter()
layers = Counter()
slices = Counter()
interiors = Counter()
gaps = Counter()
lc_fail = Counter()
um_fail = Counter()
closest = {}
witness = {}

def inspect(ds, P, Q):
    products[len(set(ds))] += 1
    F, direct = defaultdict(dict), defaultdict(dict)
    for (a,m,b,h), n in P.items():
        if m < 0:
            F[-m][a,b,h] = n
    for (a,k,b,h), n in Q.items():
        if k > 0:
            direct[k][a,b,h] = n
    assert F.keys() == direct.keys()
    for k, f in F.items():
        H = quotient(f, k)
        assert H == direct[k], (ds, k, H, direct[k])
        layers[k] += 1
        for axis, name in enumerate(("u", "v")):
            lines = defaultdict(dict)
            for e, n in H.items():
                lines[e[1-axis], e[2]][e[axis]] = n
            for fixed, line in lines.items():
                slices[name] += 1
                lo, hi = min(line), max(line)
                seq = [line.get(a, 0) for a in range(lo, hi+1)]
                gaps[name] += int(0 in seq)
                desc = False
                um_bad = False
                for L, R in zip(seq, seq[1:]):
                    if desc and L < R:
                        um_bad = True
                    desc |= L > R
                um_fail[name] += int(um_bad)
                lc_bad = False
                for t in range(1, len(seq)-1):
                    L, C, R = seq[t-1:t+2]
                    interiors[name] += 1
                    if L*R:
                        num, den = C*C, L*R
                        old = closest.get(name)
                        if old is None or num*old[1] < old[0]*den:
                            closest[name] = (num, den, (ds, -k, fixed, lo+t, (L,C,R)))
                        if num < den:
                            lc_fail[name] += 1
                            lc_bad = True
                if lc_bad or um_bad:
                    key = (len(ds), len(set(ds)), ds)
                    if name not in witness or key < witness[name][0]:
                        witness[name] = (key, dict(Counter(ds)), -k, fixed, lo, seq, sorted(H.items()))

def visit(ds, start, P, Q):
    inspect(ds, P, Q)
    if len(ds) == 6:
        return
    for i in range(start, len(diags)):
        d = diags[i]
        if (d not in ds and len(set(ds)) == 3) or any(crosses(d,e) for e in ds):
            continue
        visit(ds+(d,), i, mul(P, fan[d]), mul(Q, flip[d]))

visit((), 0, one, one)
assert products == {0:1, 1:84, 2:840, 3:1680}
print("Products by number of distinct factors:", dict(sorted(products.items())))
print("Nonzero quotient layers by k=-m:", dict(sorted(layers.items())))
for name in ("u", "v"):
    print(name, "nonzero slices, interior triples, gapped slices, violating triples, nonunimodal slices:",
          slices[name], interiors[name], gaps[name], lc_fail[name], um_fail[name])
    if name in closest:
        n, d, detail = closest[name]
        print("Minimum C^2/(LR) with LR>0:", Fraction(n,d),
              "(factors with repetition, m, (other exponent,w exponent), center exponent, triple):", detail)
    if name in witness:
        print("WITNESS (order key, multiplicities, m, fixed exponents, first exponent, sequence, quotient):",
              witness[name])
print("All nonzero negative-z layers divided exactly and agreed coefficientwise with flipped-seed Ptolemy.")
```
