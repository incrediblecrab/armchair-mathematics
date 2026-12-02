```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
import sympy as sp

z, q = sp.symbols("z q")

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    f = sp.Poly.from_list(g[::-1], gens=z, domain=sp.QQ).sqf_part()
    seq = f.sturm()
    return (f.degree(),
            variations(p.LC() * (-1)**p.degree() for p in seq),
            variations(p.eval(0) for p in seq))

def pointed_side(r, port):
    # Attributes: deletion rank, spans port, also a contraction flat.
    n = len(r).bit_length() - 1
    p = 1 << port
    bits = [1 << i for i in range(n) if i != port]
    flats = {}
    for s in range(len(r)):
        if s & p:
            continue
        adds = [s | b for b in bits if not s & b]
        if all(r[t] > r[s] for t in adds):
            flats[s] = (r[s], r[s | p] == r[s],
                        all(r[t | p] > r[s | p] for t in adds))
    # Equal signatures have identical counts of upper flats of each type.
    ids, signatures, attr, upper = {}, {}, [], []
    for s in sorted(flats, key=lambda s: -r[s]):
        u = Counter(i for t, i in ids.items() if s & t == s)
        key = (flats[s], tuple(sorted(u.items())))
        if key not in signatures:
            i = signatures[key] = len(attr)
            attr.append(flats[s])
            u[i] = 1
            upper.append(dict(u))
        ids[s] = signatures[key]
    return attr, upper, ids[0]

pairs = (3, 12, 48, 192)
hyp = {a | b for a, b in combinations(pairs, 2)} - {48 | 192}
vr = [min(4, s.bit_count()) - int(s in hyp) for s in range(256)]
vamos = {name: pointed_side(vr, i) for name, i in [('A', 0), ('C', 4)]}

edges = [(6, i) for i in range(6)] + [(i, (i+1) % 6) for i in range(6)]
def graphic_rank(mask):
    parent = list(range(7))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    r = 0
    for i, (a, b) in enumerate(edges):
        if mask & (1 << i):
            u, v = root(a), root(b)
            if u != v:
                parent[u] = v
                r += 1
    return r
wr = [graphic_rank(s) for s in range(4096)]

def solve(A, B):
    aa, au, a0 = A
    ba, bu, b0 = B
    rank = {(a, b): i+j-int(c and e)
            for a, (i, c, k) in enumerate(aa)
            for b, (j, e, l) in enumerate(ba)
            if (not c or l) and (not e or k)}
    assert max(rank.values()) == 9 and list(rank.values()).count(9) == 1
    h = {}
    for a, b in sorted(rank, key=rank.get, reverse=True):
        s = (a, b)
        d = 9-rank[s]
        if not d:
            h[s] = [1]
            continue
        # QH*=R, collecting upper H* by rank jump before multiplying by Q.
        rows = {}
        for u, m in au[a].items():
            for v, n in bu[b].items():
                t = (u, v)
                if t == s or t not in rank:
                    continue
                j = rank[t]-rank[s]
                assert j > 0
                ht = h[t]
                row = rows.setdefault(j, [0]*len(ht))
                for i, c in enumerate(ht):
                    row[i] += m*n*c
        out = [0]*d + [(-1)**d]
        for j, row in rows.items():
            sign = (-1)**(j+1)
            for i, c in enumerate(row):
                for k in range(i, i+j+1):
                    out[k] += sign*c
        assert out.pop() == 0 and out == out[::-1]
        h[s] = out
    rem = h[a0, b0].copy()
    g = []
    for i in range(5):
        c = rem[i]
        g.append(c)
        for j in range(9-2*i):
            rem[i+j] -= c*comb(8-2*i, j)
    assert not any(rem)
    nf = sum(au[a0][a]*bu[b0][b] for a, b in rank)
    return g, nf

for edge, i in [('spoke', 0), ('rim', 6)]:
    wheel = pointed_side(wr, i)
    for name, A in vamos.items():
        g, nf = solve(A, wheel)
        print('wheel', name, edge, 'flats', nf, 'gamma', g,
              'sqf-degree,V(-inf),V(0)', sturm(g), flush=True)

def pg(Q):
    @cache
    def G(n, k):
        if k < 0 or k > n:
            return 0
        if k == 0 or k == n:
            return 1
        return G(n-1, k-1) + Q**k * G(n-1, k)
    states = [(d, False) for d in range(6)] + [(d, True) for d in range(2, 7)]
    attr = [(d, c, c or d == 0) for d, c in states]
    upper = []
    for d, c in states:
        row = {}
        for j, (e, f) in enumerate(states):
            if e < d:
                continue
            total = G(6-d, e-d)
            through = total if c else G(5-d, e-d-1)
            m = through if f else total-through
            if m:
                row[j] = m
        upper.append(row)
    return attr, upper, 0

def interpolate(vals):
    # Newton forward interpolation at q=2,...,17.
    ans = sp.Poly(0, q, domain=sp.QQ)
    basis = sp.Poly(1, q, domain=sp.QQ)
    for k in range(len(vals)):
        ans += vals[0]*basis
        vals = [b-a for a, b in zip(vals, vals[1:])]
        basis = (basis * sp.Poly(q-2-k, q, domain=sp.QQ)).quo_ground(k+1)
    return ans.set_domain(sp.ZZ)

# Along any chain the PG multiplicities have total q-degree at most
# sum (e-d)(6-e) <= 5+4+3+2+1 = 15, so 16 evaluations suffice.
for name, A in vamos.items():
    samples = [solve(A, pg(i))[0] for i in range(2, 18)]
    polys = [interpolate(list(col)) for col in zip(*samples)]
    for Q in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 27, 64, 1024):
        g = [int(p.eval(Q)) for p in polys]
        if Q > 17:
            assert g == solve(A, pg(Q))[0]
        cert = sturm(g)
        if Q in (2, 1024) or cert != (4, 4, 0):
            print('PG', name, Q, 'gamma', g, 'sqf-degree,V(-inf),V(0)', cert, flush=True)
    e, d, c, b, a = polys
    I = 12*a*e - 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    disc = (4*I**3 - J**2).exquo_ground(27)
    for label, p in [('constant', e), ('leading', a), ('discriminant', disc)]:
        k = min(m[0] for m, v in p.terms())
        reduced = p.exquo(sp.Poly(q**k, q))
        shifted = reduced.shift(2)
        print('PG all-q', name, label, 'q-valuation', k, 'reduced degree', reduced.degree(),
              'sign at 2', sp.sign(shifted.eval(0)),
              'Descartes variations after shift', variations(shifted.all_coeffs()), flush=True)
    print('PG', name, 'gamma coefficient polynomials as (q-valuation, low-to-high coefficients)')
    for p in polys:
        k = min(m[0] for m, v in p.terms())
        print(k, [p.nth(j) for j in range(k, p.degree()+1)])
```
