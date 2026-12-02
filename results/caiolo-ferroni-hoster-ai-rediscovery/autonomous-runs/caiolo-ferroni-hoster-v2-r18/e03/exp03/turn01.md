```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, prod
import sympy as sp

t = sp.Symbol("t")
fields = (3, 5, 7, 11, 17, 31)
selections = [frozenset(s) for j in (1, 2) for s in combinations((0, 1, -1), j)]
zero = (0, 0, 1)
results = {}
sturm_counts = Counter()

def exact(a, b):
    c, rem = divmod(a, b)
    assert rem == 0, (a, b)
    return c

def signs(n):
    return (1, -1) if n else (1,)

def variations(seq):
    s = [1 if v > 0 else -1 for v in seq if v != 0]
    return sum(a != b for a, b in zip(s, s[1:]))

def experiment(q):
    minus = 1 if q % 4 == 1 else -1
    squares = {i*i % q for i in range(1, q)}
    ns = next(i for i in range(1, q) if i not in squares)
    char = [0] + [1 if i in squares else -1 for i in range(1, q)]
    types = [(n, a, d) for n in range(11) for a in range(n+1) for d in signs(n-a)]

    def lines(n):
        return (q**n-1)//(q-1)

    @cache
    def gaussian(n, j):
        if j == 0 or j == n:
            return 1
        return gaussian(n-1, j-1) + q**j * gaussian(n-1, j)

    @cache
    def order(n, d):
        if not n:
            assert d == 1
            return 1
        m = n//2
        if n % 2:
            return 2*q**(m*m)*prod(q**(2*i)-1 for i in range(1, m+1))
        return 2*q**(m*(m-1))*(q**m-minus**m*d)*prod(q**(2*i)-1 for i in range(1, m))

    def singular_lines(n, d):
        if n % 2:
            return lines(n-1)
        return lines(n-1) + minus**(n//2)*d*q**(n//2-1)

    @cache
    def nondeg_children(n, d):
        row = {}
        iso = 1
        for b in range(n//2+1):
            if b:
                iso = exact(iso*singular_lines(n-2*b+2, d*minus**(b-1)), lines(b))
            if not iso:
                break
            k, det = n-2*b, d*minus**b
            for s in range(k+1):
                for e in signs(s):
                    if det*e not in signs(k-s):
                        continue
                    row[b+s, b, e] = iso*exact(order(k, det), order(s, e)*order(k-s, det*e))
        return row

    # An independent vector count for diag(1,...,1,D), D=1 or the nonsquare ns.
    @cache
    def values(k, d):
        if not k:
            assert d == 1
            return (1,) + (0,)*(q-1)
        previous = values(k-1, 1)
        vals = [0]*q
        for u in range(q):
            h = (1 if d == 1 else ns)*u*u
            for z, count in enumerate(previous):
                vals[(z+h) % q] += count
        return tuple(vals)

    C, points = {}, {}
    for P in types:
        n, a, d = P
        k = n-a
        row = Counter()
        for ell in range(a+1):
            for (s, b, e), count in nondeg_children(k, d).items():
                row[s+ell, b+ell, e] += gaussian(a, ell)*q**(s*(a-ell))*count
        C[P] = row
        assert row[P] == row[zero] == 1
        for j in range(n+1):
            assert sum(v for U, v in row.items() if U[0] == j) == gaussian(n, j)

        vals = values(k, d)
        points[P] = {
            e: exact(q**a*sum(v for z, v in enumerate(vals) if char[z] == e)-int(e == 0), q-1)
            for e in (0, 1, -1)
        }

        # Independently recover the containment row via normal lines and hyperplane flags.
        hyp = Counter()
        if a:
            hyp[n-1, a-1, d] = q**k*lines(a)
        for e in (0, 1, -1):
            normals = exact(sum(v for z, v in enumerate(vals) if char[z] == e)-int(e == 0), q-1)
            if normals:
                U = (n-1, a+1, d*minus) if e == 0 else (n-1, a, d*e)
                hyp[U] += normals
        assert hyp == {U:v for U,v in row.items() if U[0] == n-1}
        via_hyp = Counter()
        for H, h in hyp.items():
            for U, c in C[H].items():
                via_hyp[U] += h*c
        assert via_hyp == {U:v*lines(n-U[0]) for U,v in row.items() if U != P}

    for S in selections:
        selected = {P:sum(points[P][e] for e in S) for P in types}
        kept = {P for P in types if P == zero or all(
            selected[P] > selected[U] for U in C[P] if U[0] == P[0]-1)}
        F, flags = {zero:[1]}, {zero:[1]}
        for P in types:
            if P == zero or P not in kept:
                continue
            n, a, d = P
            inv = [0]*(n+1)
            f = [0]*(1 << (n-1))
            f[0] = 1
            lower = [(U, c) for U, c in C[P].items() if U in kept and U != P]
            for U, c in lower:
                j = U[0]
                gap = n-j
                mult = (-1)**gap*c
                for i, v in enumerate(F[U]):
                    term = mult*v
                    for h in range(i, i+gap+1):
                        inv[h] -= term
                if j:
                    bit = 1 << (j-1)
                    for mask, v in enumerate(flags[U]):
                        f[bit | mask] += c*v
            F[P], flags[P] = inv, f
            if a or n not in (9, 10):
                continue

            # H* = T^{-1} Z(-x), with T(d)=(-1)^d(1+x+...+x^d).
            Hstar = inv.copy()
            for U, c in lower:
                gap = n-U[0]
                for i, v in enumerate(F[U]):
                    Hstar[i+gap] += (-1)**gap*c*v
            assert Hstar.pop() == 0

            # Transform all rank-selected flag counts and compare every coefficient.
            h = f.copy()
            for i in range(n-1):
                bit = 1 << i
                for mask in range(len(h)):
                    if mask & bit:
                        h[mask] -= h[mask ^ bit]
            assert min(h) >= 0
            G = [0]*5
            full = len(h)-1
            for mask in range(1 << (n-2)):
                if not (mask & (mask << 1)):
                    G[mask.bit_count()] += h[full ^ mask]
            check = [0]*n
            for i, v in enumerate(G):
                for j in range(n-2*i):
                    check[i+j] += v*comb(n-1-2*i, j)
            assert Hstar == check and G[0] > 0

            poly = sp.Poly.from_list(G[::-1], t, domain=sp.QQ)
            g = poly.exquo(poly.gcd(poly.diff()))
            st = g.sturm()
            left = variations([p.LC()*(-1)**p.degree() for p in st])
            right = variations([p.eval(0) for p in st])
            key = (q, n, d, S)
            results[key] = tuple(G)
            sturm_counts[n, poly.degree(), g.degree(), left, right] += 1
            if left-right != g.degree():
                print("HIT (q,rank,det,selection)", q, n, d, sorted(S),
                      "diag last entry", 1 if d == 1 else ns, "G ascending", G,
                      "H* ascending", Hstar, "Sturm variations", (left,right),
                      "squarefree degree", g.degree(), flush=True)
            if q == 3 and d == 1 and S == {0}:
                print("EXAMPLE", key, "rank counts",
                      [sum(c for U,c in C[P].items() if U in kept and U[0] == j) for j in range(n+1)],
                      "maximal flags", f[full], "G ascending", G, "Sturm", (left,right), flush=True)

    for n in (9, 10):
        for d in (1, -1):
            for S in selections:
                assert results[q,n,d,S] == results[q,n,d*(-1)**n,frozenset(-e for e in S)]
        print("FIELD/RANK", q, n, "tested", 12, "distinct G",
              len({results[q,n,d,S] for d in (1,-1) for S in selections}), flush=True)

for q in fields:
    experiment(q)
assert len(results) == 144
print("STURM histogram (rank,degree,squarefree degree,V(-inf),V(0)):", sorted(sturm_counts.items()))

# Look for short exact common sign certificates, allowing the test variable to scale by q.
grid = sorted({-Fraction(m,16)*Fraction(2)**e for m in range(16,32) for e in range(-14,15)})
def evalsign(G, z):
    a,b = z.as_integer_ratio()
    val = sum(c*a**i*b**(4-i) for i,c in enumerate(G))
    return (val > 0) - (val < 0)

def separators(rows):
    runs = []
    for z in grid:
        signs_at_z = {evalsign(G, scale*z) for G,scale in rows}
        s = signs_at_z.pop() if len(signs_at_z) == 1 else 0
        if not runs or runs[-1][0] != s:
            runs.append((s, []))
        runs[-1][1].append(z)
    picks = []
    for s, zs in runs:
        if s == (-1,1,-1)[len(picks)]:
            picks.append(min(zs, key=lambda x:(x.denominator,abs(x.numerator))))
            if len(picks) == 3:
                return tuple(map(str,picks))
    return None

for n in (9,10):
    rows = [(G,q) for (q,r,d,S),G in results.items() if r == n]
    cert = separators(rows)
    print("RANK", n, "common separators in t/q:", cert)
    if cert is None:
        print("by field:", [(q,separators([(G,q) for G,field in rows if q == field])) for q in fields])
```
