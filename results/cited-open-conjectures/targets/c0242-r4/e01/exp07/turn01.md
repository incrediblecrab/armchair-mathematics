```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
from sympy import Poly, symbols, ZZ

M = symbols("M")
by_width = defaultdict(list)

def strides(ds=(), w=0):
    if len(ds) == 4:
        terms = [(0, 1)]
        for d in ds:
            terms += [(s+d, -sign) for s, sign in terms]
        by_width[w].append((ds, terms))
        return
    for d in range(w + 1 + (w % 2), 49-w, 2):
        strides(ds+(d,), w+d)

strides()
assert min(by_width) == 20

def mul_linear(a, c):
    return [a[0]] + [x+c*y for x, y in zip(a[1:], a)] + [c*a[-1]]

def div_linear(a, c):
    q = [a[0]]
    for x in a[1:-1]:
        q.append(x-c*q[-1])
    assert a[-1] == c*q[-1]
    return q

def basis(w, r):
    # Descending coefficients of D(M)*Q_s(M), including s=0 and s=W.
    b = [1]
    for i in range(1, w+1):
        b = mul_linear(b, r+i)
    bs = [b]
    for s in range(w):
        bs.append(mul_linear(div_linear(bs[-1], r+s+1), -r-s))
    return bs

def moments_at(m, r, terms, maxj):
    q = [Fraction(1)]
    for s in range(max(s for s, _ in terms)):
        q.append(q[-1] * Fraction(m-r-s, m+r+s+1))
    return [sum(sign*(r+s)**j*q[s] for s, sign in terms)
            for j in range(0, maxj+1, 2)]

gcd_degrees = Counter()
root_counts = Counter()
examples = {}
hits = []
checks = 0
for w, cases in sorted(by_width.items()):
    radii = sorted(set(range(1, 17)) | {31, 63, 95, 127, 159, 191, 223,
                                        255, 511, 1023, 32767-w})
    for r in radii:
        bs = basis(w, r)
        for ds, terms in cases:
            p0 = [0]*(w+1)
            p2 = [0]*(w+1)
            for s, sign in terms:
                t = sign*(r+s)**2
                for i, v in enumerate(bs[s]):
                    p0[i] += sign*v
                    p2[i] += t*v
            A, B = (Poly.from_list(p, M, domain=ZZ) for p in (p0, p2))
            if r == 1 and ds == cases[0][0]:
                D = prod(32767+r+i for i in range(1, w+1))
                assert [Fraction(int(p.eval(32767)), D) for p in (A, B)] == moments_at(32767, r, terms, 2)
                checks += 1
            g = A.gcd(B).primitive()[1]
            gcd_degrees[int(g.degree())] += 1
            if ds == (1,3,5,11) and r in (1,127):
                print("sample", ds, r, "degrees", A.degree(), B.degree(),
                      "primitive gcd", g.as_expr(), flush=True)
            if g.degree() == 0:
                continue
            for z in g.ground_roots():
                if not z.is_Integer:
                    root_counts["noninteger rational"] += 1
                    continue
                m = int(z)
                if m < r+w:
                    kind = "outside radius bound"
                else:
                    h = (m+1).bit_length()-1
                    allowed = (1 << h) == m+1 and h >= 15 and (h-3) % 12 == 0
                    kind = "permitted" if allowed else "wrong dimension"
                    if allowed:
                        ev = moments_at(m, r, terms, 32)
                        assert ev[:2] == [0, 0]
                        hits.append((ds, r, (h-3)//12, 2*m,
                                     next(j for j, v in zip(range(0,33,2), ev) if v)))
                root_counts[kind] += 1
                examples.setdefault(kind, (ds, r, m))
print("width limit 48; stride quadruples", sum(map(len, by_width.values())),
      "parameter sets", sum(gcd_degrees.values()), "normalization checks", checks)
print("primitive gcd degree histogram", sorted(gcd_degrees.items()))
print("common root counts", dict(root_counts), "examples", examples)
print("certified hits (strides,r,u,n,exact deficit)", hits)
```
