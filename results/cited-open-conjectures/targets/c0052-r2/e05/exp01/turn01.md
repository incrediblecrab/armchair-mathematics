```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, gcd
import sympy as S

z = S.Symbol("z")

def triples(n):
    for a in range(n + 1):
        for b in range(n - a + 1):
            yield a, b, n - a - b

@cache
def cycle(d, k):
    if 2*k > d:
        return 0, 0
    # Second entry is (k/d) C(d,k), including k=0.
    h = comb(d-k-1, k-1) if k else 0
    return comb(d-k, k) + h, h

@cache
def transition(l, r):
    ans = []
    for m in triples(r):
        terms = [cycle(r+j, k) for j, k in zip(l, m)]
        (A, a), (B, b), (C, c) = terms
        num = l[0]*a*B*C + l[1]*A*b*C + l[2]*A*B*c
        w, rem = divmod(num, r)
        assert not rem
        if w:
            out = tuple(j+r-2*k for j, k in zip(l, m))
            assert min(out) >= 0
            ans.append((out, w))
    return tuple(ans)

@cache
def formal(l, r):
    # Direct coefficient of A^lx B^ly C^lz using A=x+uBC and cyclically.
    if r == 0:
        return {l: 1}
    if not any(l):
        return {}
    j = next(i for i in range(3) if l[i])
    rest = list(l)
    rest[j] -= 1
    ans = Counter()
    for out, w in formal(tuple(rest), r).items():
        e = list(out)
        e[j] += 1
        ans[tuple(e)] += w
    for i in range(3):
        if i != j:
            rest[i] += 1
    ans.update(formal(tuple(rest), r-1))
    return dict(ans)

tests = terms = 0
for v in range(1, 9):
    for l in triples(v):
        for r in range(1, 10-v):
            direct = formal(l, r)
            assert direct == dict(transition(l, r)), (l, r, direct, transition(l, r))
            tests += 1
            terms += len(direct)
print("Through output size 8: monomial/block comparisons, nonzero coefficients:", tests, terms, flush=True)

@cache
def comps(n):
    if not n:
        return ((),)
    return tuple((j,) + p for j in range(1, n+1) for p in comps(n-j))

@cache
def enumerator(p):
    if not p:
        return {(1, 0, 0): 1}
    f = Counter()
    for l, w in enumerator(p[:-1]).items():
        for out, k in transition(l, p[-1]):
            f[out] += w*k
    return f

def rows(p):
    n = sum(p)//2
    table = defaultdict(dict)
    for l, w in enumerator(p[:-1]).items():
        for (x, y, zz), k in transition(l, p[-1]):
            i, j = x//2, y//2
            assert j + zz//2 == n-i
            g = table[i].setdefault(l[0], [0]*(n-i+1))
            g[j] += w*k
    return table

def gamma(row):
    d = len(row)-1
    h = list(row)
    result = []
    for j in range(d//2+1):
        c = h[j]
        result.append(c)
        for k in range(d-2*j+1):
            h[j+k] -= c*comb(d-2*j, k)
    assert not any(h), row
    while result[-1] == 0:
        result.pop()
    return tuple(result)

def primitive(h):
    g = gcd(*h)
    return tuple(c//g for c in h)

def poly(h):
    return S.Poly.from_list(list(reversed(h)), z, domain=S.ZZ)

@cache
def separators(gs):
    D = max(map(len, gs))-1
    if not D:
        return "strict", (), ()
    assert all(g[-1] > 0 for g in gs), gs
    ps = [poly(g) for g in gs]
    # Joint exact isolation identifies shared roots and retains multiplicities.
    iso = S.polys.polytools.intervals(ps, eps=S.Rational(1, 1000))
    ranks = [[] for _ in ps]
    for k, (iv, multiplicities) in enumerate(iso):
        for j, m in multiplicities.items():
            ranks[j].extend([k]*m)
    for j, rr in enumerate(ranks):
        if len(rr) != ps[j].degree():
            return "nonreal group", (j,), tuple(iso)
        if rr and iso[rr[-1]][0][1] > 0:
            if ps[j].count_roots(0, S.oo) > int(ps[j].eval(0) == 0):
                return "positive gamma root", (j,), tuple(iso)
    # Pad lower degrees at -infinity (limit with positive leading coefficients).
    ranks = [[-1]*(D-len(rr)) + rr for rr in ranks]
    strict = True
    for k in range(D-1):
        left = max(range(len(gs)), key=lambda j: ranks[j][k])
        right = min(range(len(gs)), key=lambda j: ranks[j][k+1])
        a, b = ranks[left][k], ranks[right][k+1]
        if a > b or b == -1:
            return "no separator", (k, left, right, a, b), tuple(iso)
        strict &= a < b
    return ("strict" if strict else "weak"), (), ()

@cache
def sturm(h):
    q = poly(h).sqf_part()
    seq = q.sturm()
    def variations(signs):
        s = [v for v in signs if v]
        return sum(a != b for a, b in zip(s, s[1:]))
    vminus = variations([S.sign(f.LC())*(-1)**f.degree() for f in seq])
    vzero = variations([S.sign(f.eval(0)) for f in seq])
    vplus = variations([S.sign(f.LC()) for f in seq])
    return int(q.degree()), (vminus, vzero, vplus)

counts = Counter()
by_size = {}
examples = {}
for N in range(1, 12):
    local = Counter()
    for p in sorted(comps(N), key=lambda h: (len(h), h)):
        for i, groups in sorted(rows(p).items()):
            xs = sorted(groups)
            gs = tuple(gamma(groups[x]) for x in xs)
            kind, witness, iso = separators(tuple(map(primitive, gs)))
            local[kind] += 1
            summed = tuple(map(sum, zip(*(groups[x] for x in xs))))
            degree, vs = sturm(primitive(summed))
            if vs[0]-vs[2] < degree:
                print("ACTUAL COUNTEREXAMPLE:", p, i, "P ascending", summed, "sqf degree, Sturm", degree, vs)
                raise SystemExit
            counts["sum rows"] += 1
            counts["sum distinct real roots"] += degree
            if len(xs) >= 2:
                counts["multiple groups"] += 1
            if kind not in ("strict", "weak"):
                keys = ["first obstruction"]
                if i > 0:
                    keys.append("interior obstruction")
                if all(g[0] for g in gs):
                    keys.append("obstruction without a zero constant")
                for key in keys:
                    if key not in examples:
                        examples[key] = (p, i, dict(zip(xs, gs)), kind, witness, iso, summed, degree, vs)
    by_size[N] = dict(local)

print("Exact common-separator status by total size:", by_size)
print("Actual row totals:", dict(counts))
for key, example in examples.items():
    print(key, "(profile, i, gamma groups ascending keyed by incoming x, status, witness, isolation, P ascending, sqf degree, Sturm at -inf/0/+inf):", example)
```
