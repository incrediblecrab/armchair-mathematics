```python
from itertools import product
from math import comb
import sympy as sp

# Rebuild the unequal-leg example from its columns, without grouped flat counts.
r, p = 7, 3
sizes = (2, 2, 2, 2, 3, 3, 3)
cols, legs = [], []
for i, s in enumerate(sizes):
    v = tuple(int(i == j) if i < r-1 else p-1 for j in range(r-1))
    legs.append(tuple(range(len(cols), len(cols)+s)))
    cols.extend(v+(a,) for a in range(s))
n = len(cols)
E = (1 << n)-1
rank = bytearray(1 << n)

def extend(basis, column):
    row = list(column)
    for i, b in enumerate(basis):
        c = row[i]
        if not c:
            continue
        if b is None:
            inv = pow(c, -1, p)
            pivot = tuple(a*inv % p for a in row)
            return basis[:i]+(pivot,)+basis[i+1:]
        row = [(a-c*d) % p for a, d in zip(row, b)]
    return basis

def build(start, mask, basis, d):
    rank[mask] = d
    for j in range(start, n):
        new = extend(basis, cols[j])
        build(j+1, mask | (1 << j), new, d + (new is not basis))

build(0, 0, (None,)*r, 0)
assert rank[E] == r

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

balanced = []
for labels in product(*(range(s) for s in sizes)):
    if sum(labels) % p == 0:
        F = sum(1 << leg[a] for leg,a in zip(legs,labels))
        assert rank[F] == r-1
        assert all(rank[F ^ b] == r-1 for b in bits(F))
        assert all(rank[F | b] == r for b in bits(E ^ F))
        balanced.append(F)
assert len(balanced) == 144

def top_column(k):
    rk = rank.copy()
    for F in balanced[:k]:
        rk[F] = r
    levels = [[] for _ in range(r+1)]
    for F,d in enumerate(rk):
        if all(rk[F | b] > d for b in bits(E ^ F)):
            levels[d].append(F)
    assert levels[0] == [0] and levels[r] == [E]
    H = {E:(1,)}
    for i in reversed(range(r)):
        for F in levels[i]:
            a = [0]*(r-i) + [(-1)**(r-i)]
            for j in range(i+1, r+1):
                subtotal = [0]*max(1,r-j)
                for Y in levels[j]:
                    if F & Y == F:
                        for m,c in enumerate(H[Y]):
                            subtotal[m] += c
                for m,c in enumerate(subtotal):
                    for z in range(j-i+1):
                        a[m+z] -= (-1)**(j-i)*c
            assert a[-1] == 0
            H[F] = tuple(a[:-1])
    return tuple(map(len, levels)), H[0]

def gamma(h):
    d = len(h)-1
    assert h == h[::-1]
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def variations(signs):
    s = [x for x in signs if x]
    return sum(a != b for a,b in zip(s,s[1:]))

x = sp.Symbol("x")
for k in (0, 1, 72, 143, 144):
    levels,h = top_column(k)
    g = gamma(h)
    assert g == tuple(a+k*b for a,b in zip((1146,61578,229330,53808),(1,114,720,272)))
    P = sp.Poly.from_list(h[::-1], x, domain=sp.QQ)
    st = P.sturm()
    assert P.gcd(P.diff()).degree() == 0
    v = (variations([sp.sign(q.LC())*(-1)**q.degree() for q in st]),
         variations([sp.sign(q.eval(0)) for q in st]))
    print("k, flat counts, H* ascending, Sturm variations at -inf and 0:",
          k, levels, h, v, flush=True)
```
