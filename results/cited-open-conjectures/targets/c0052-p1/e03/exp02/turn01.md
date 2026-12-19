```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, gcd

@cache
def transitions(a, r):
    # h counts splits of each of the three vertex types in this label block.
    row = []
    for hx in range(r + 1):
        for hy in range(r - hx + 1):
            h = (hx, hy, r - hx - hy)
            b = tuple(v + r - 2*k for v, k in zip(a, h))
            if min(b) < 0:
                continue
            A, B, C = (comb(v+k, k) for v, k in zip(b, h))
            X, Y, Z = (comb(v+k-1, k-1) if k else 0 for v, k in zip(b, h))
            w = A*B*C - A*Y*Z - B*X*Z - C*X*Y - 2*X*Y*Z
            assert w >= 0
            if w:
                row.append((b, w))
    n = sum(a)
    assert sum(w for _, w in row) * (n+2*r) == n * comb(n+2*r, r)
    return tuple(row)

@cache
def bounded_row(a, r, cap):
    return tuple((b, w) for b, w in transitions(a, r) if b[0]+b[1] <= cap)

def insert(P, r, cap):
    Q = defaultdict(int)
    for a, v in P.items():
        for b, w in bounded_row(a, r, cap):
            Q[b] += v*w
    return dict(Q)

root = {(1, 0, 0): 1}
assert insert(insert(root, 2, 5), 2, 5) == {
    (3, 2, 0): 3, (3, 0, 2): 3,
    (1, 4, 0): 1, (1, 2, 2): 10, (1, 0, 4): 1,
}  # Lin–Ma, Example 1.9

def primitive(p):
    p = tuple(p)
    k = next((k for k, v in enumerate(p) if v), len(p))
    p = p[k:]
    if not p:
        return ()
    g = gcd(*p)
    return tuple(v//g for v in p)

def negative_remainder(a, b):
    # Descending coefficients. Scale only by positive factors to preserve Sturm signs.
    if len(b) == 1:
        return ()
    while len(a) >= len(b):
        s = abs(b[0])
        k = a[0] if b[0] > 0 else -a[0]
        a = primitive([s*v - k*w for v, w in zip(a, b)] +
                      [s*v for v in a[len(b):]])
    return tuple(-v for v in a)

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(p):
    p = primitive(p)
    assert p
    degree = len(p) - 1
    seq = [p]
    q = primitive((degree-k)*v for k, v in enumerate(p[:-1]))
    while q:
        seq.append(q)
        p, q = q, negative_remainder(p, q)
    sf_degree = degree - (len(seq[-1])-1)
    vm = variations(f[0]*(-1)**(len(f)-1) for f in seq)
    v0 = variations(f[-1] for f in seq)
    vp = variations(f[0] for f in seq)
    return sf_degree, vm, v0, vp

assert sturm((1, 5, 6)) == (2, 2, 0, 0)
assert sturm((1, 0, 1)) == (2, 1, 1, 1)
assert sturm((1, 2, 1)) == (1, 1, 0, 0)

def coefficients(P, i, last):
    return tuple(P.get((2*i+1, 2*j, 70-2*i-2*j), 0) for j in range(last+1))

pairs = {"A": (2, 5), "B": (5, 2)}
hist = {1: Counter(), 2: Counter()}
distinct = {1: set(), 2: set()}
constants = {1: [], 2: []}
hits = []

def visit(word, P):
    if len(word) < 10:
        for letter, (r, s) in pairs.items():
            visit(word+letter, insert(insert(P, r, 17), s, 17))
        return
    for i in (1, 2):
        c = coefficients(P, i, 6)
        assert all(v > 0 for v in c)
        d = 35-i
        J = tuple(comb(d-j, 6-j)*v for j, v in enumerate(c))
        stats = sturm(J)
        hist[i][stats] += 1
        distinct[i].add(primitive(J))
        constants[i].append((c[0], word))
        sf, vm, _, vp = stats
        if sf > vm-vp:
            hits.append((word, i, c, J, stats))

visit("", root)
print("A=(2,5), B=(5,2); Sturm key=(square-free degree,V(-inf),V(0),V(+inf))")
for i in (1, 2):
    assert sum(hist[i].values()) == 1024
    print("i =", i, "Sturm histogram:", dict(hist[i]),
          "distinct sextics up to scaling:", len(distinct[i]))
    print("c0 min and max (value, word):", min(constants[i]), max(constants[i]))
print("Seven-coefficient hits:", len(hits))
if hits:
    from sympy import Poly, symbols, ZZ
    word, i, c, J, stats = hits[0]
    blocks = tuple(r for letter in word for r in pairs[letter])
    P = root
    for r in blocks:
        P = insert(P, r, 71)
    full = coefficients(P, i, 35-i)
    assert full[:7] == c and full == full[::-1]
    t = symbols("t")
    sqf = Poly.from_list(list(reversed(full)), t, domain=ZZ).sqf_part()
    sf, vm, v0, vp = sturm(tuple(map(int, sqf.all_coeffs())))
    assert sf == sqf.degree() and sf > vm-vp
    print("Counterexample multiplicities:", blocks, "i:", i)
    print("J descending coefficients:", J, "J Sturm:", stats)
    print("Full slice ascending coefficients:", full)
    print("Full square-free degree:", sf, "variations:", (vm, v0, vp),
          "distinct nonreal-root deficit:", sf-(vm-vp))
```
