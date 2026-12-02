```python
from collections import Counter
from math import comb, factorial
from tempfile import NamedTemporaryFile
import json
import sympy as sp

start = 1 | 4 | 8 | 64
masks = [start] + [i for i in range(64, 128) if i != start]
states = [(0, 0)] + [(d, i) for d in range(1, 8)
                      for i in range(1 << (d-1), 1 << d)]
children = {}
for d, i in states:
    c = Counter()
    for s in range(1 << d):
        if s and not (i & (1 << (s.bit_length()-1))):
            continue
        p = [a for a in range(d) if (s >> a) & 1]
        k = len(p)
        j = sum(((i >> a) & 1) << h for h, a in enumerate(p))
        e = sum(a-h for h, a in enumerate(p))
        c[k, j, e] += 1
    children[d, i] = c

def compute(q, m):
    F, G = {}, {}
    for d, i in states:
        sub = Counter()
        for (k, j, e), n in children[d, i].items():
            sub[k, j] += n*q**e
        for l in range(3):
            r = d+l
            if r == 0:
                F[d, i, l] = [1]
                continue
            by_gap = [[0]*(r-h+1) for h in range(r+1)]
            for (k, j), n in sub.items():
                for b in range(l+1):
                    h = r-k-b
                    if h == 0:
                        continue
                    w = n*m if (l, b) == (2, 1) else n
                    col = by_gap[h]
                    for a, v in enumerate(F[k, j, b]):
                        col[a] += w*v
            f = [0]*(r+1)
            for h in range(1, r+1):
                sign = 1 if h % 2 else -1
                for a, v in enumerate(by_gap[h]):
                    for b in range(a, a+h+1):
                        f[b] += sign*v
            F[d, i, l] = f
            if r == 9:
                H = f.copy()
                for h in range(1, r+1):
                    for a, v in enumerate(by_gap[h]):
                        H[a+h] += (-1)**h*v
                assert H[9] == 0 and H[:9] == H[:9][::-1]
                g = []
                for a in range(5):
                    g.append(H[a] - sum(g[b]*comb(8-2*b, a-b) for b in range(a)))
                assert all(H[a] == sum(g[b]*comb(8-2*b, a-b)
                                       for b in range(5) if b <= a <= 8-b)
                           for a in range(9))
                G[i] = g
    return G

def interp(values):
    out = [0]*len(values)
    basis = [1]
    for k in range(len(values)):
        a, rem = divmod(values[0], factorial(k))
        assert not rem
        for j, v in enumerate(basis):
            out[j] += a*v
        basis = [v-k*w for v,w in zip([0]+basis, basis+[0])]
        values = [b-a for a,b in zip(values, values[1:])]
    return out

def ev(row, x):
    acc = 0
    for v in reversed(row):
        acc = acc*x + v
    return acc

def calcH(g):
    return [sum(g[b]*comb(8-2*b, a-b) for b in range(5) if b <= a <= 8-b)
            for a in range(9)]

t = sp.Symbol("t")
def variations(g):
    p = sp.Poly.from_list(g[::-1], gens=t, domain=sp.QQ).sqf_part()
    chain = p.sturm()
    def V(vals):
        s = [sp.sign(v) for v in vals if v != 0]
        return sum(a != b for a,b in zip(s,s[1:]))
    return (p.degree(), V([f.LC()*(-1)**f.degree() for f in chain]),
            V([f.eval(0) for f in chain]))

# Any pivot-chain exponent is at most 21: a k-in-d step costs
# at most k(d-k) <= binom(d,2)-binom(k,2).
samples = [(compute(q, 2), compute(q, 3)) for q in range(2, 24)]
extra = compute(29, 11)
rows = {}
for i in masks:
    A = [interp([a[i][k] for a,b in samples]) for k in range(5)]
    D = [interp([b[i][k]-a[i][k] for a,b in samples]) for k in range(5)]
    assert [ev(a,27)+9*ev(d,27) for a,d in zip(A,D)] == extra[i]
    rows[i] = (A,D)
with NamedTemporaryFile("w", prefix="pivot-quartics-", suffix=".json", delete=False) as f:
    json.dump(rows, f)
    print("Exact coefficient cache (u=q-2,v=m-2):", f.name)

def discriminant(g):
    e,d,c,b,a = g
    I = 12*a*e - 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    n, rem = divmod(4*I**3-J**2, 27)
    assert rem == 0
    return n

# Exact signed Kronecker substitution.  disc has bidegree <= (126,6).
# If L bounds the coefficient 1-norm of each g_i then
# ||I|| <= 16 L^2 and ||J|| <= 137 L^3, so this radix cannot alias.
def disc_rows(A,D):
    L = max(sum(map(abs,a))+sum(map(abs,d)) for a,d in zip(A,D))
    bits = 6*L.bit_length()+22
    R = 1 << bits
    g = [ev(a,R) + (ev(d,R) << (127*bits)) for a,d in zip(A,D)]
    n = discriminant(g)
    out = []
    for j in range(7):
        row = []
        for k in range(127):
            z = n & (R-1)
            if z >= R//2:
                z -= R
            row.append(z)
            n = (n-z) >> bits
        out.append(row)
    assert n == 0
    return out

summary = Counter()
mixed = []
for i in masks:
    A,D = rows[i]
    disc = disc_rows(A,D)
    base = [a[0] for a in A]
    st = variations(base)
    assert disc[0][0] == discriminant(base)
    entries = [v for row in disc for v in row]
    endpoints_ok = all(min(A[k]+D[k]) >= 0 and A[k][0] > 0 for k in (0,4))
    positive = min(entries) >= 0 and disc[0][0] > 0
    summary[(endpoints_ok, positive, st, i==127)] += 1
    if not (positive and endpoints_ok):
        mixed.append((i,sum(v<0 for v in entries)))
    if i == start:
        print("I={1,3,4,7}: discriminant terms +,-:",sum(v>0 for v in entries),
              sum(v<0 for v in entries), "constant:",disc[0][0])
        for q in (2,3,5):
            for m in (q*q-q+1,q*q+1,q*q+q+1):
                g = [ev(a,q-2)+(m-2)*ev(d,q-2) for a,d in zip(A,D)]
                print("q,m,G, (sqf degree,V(-inf),V(0)):",q,m,g,variations(g))
                if (q,m)==(2,5):
                    print("H ascending:",calcH(g))
print("Summary (endpoints positive, shifted discriminant positive, base Sturm, full mask):",
      dict(summary))
print("Masks needing a different certificate (mask, negative terms):",mixed)
```
