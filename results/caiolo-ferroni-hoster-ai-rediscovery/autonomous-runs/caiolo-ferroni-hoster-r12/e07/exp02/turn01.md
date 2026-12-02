```python
from collections import Counter, defaultdict
from functools import cache
from math import comb
import sympy as sp

t = sp.Symbol("t")
results = defaultdict(list)

def exact_div(a, b):
    v, rem = divmod(a, b)
    assert rem == 0, (a, b)
    return v

def variations(values):
    signs = [int(sp.sign(v)) for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def test_field(q):
    squares = {i*i % q for i in range(1, q)}
    ns = next(i for i in range(1, q) if i not in squares)
    char = lambda a: 1 if a % q in squares else -1
    line = [(q**j - 1)//(q - 1) for j in range(11)]
    fact = [1]
    for j in range(1, 11):
        fact.append(fact[-1]*line[j])
    one = {e: Counter(a*i*i % q for i in range(q))
           for e, a in [(1, 1), (-1, ns)]}

    @cache
    def norms(m, e):
        if m == 0:
            assert e == 1
            return (1,) + (0,)*(q-1)
        prev = norms(m-1, 1)
        out = [0]*q
        for a, count in one[e].items():
            for b, v in enumerate(prev):
                out[(a+b) % q] += count*v
        assert sum(out) == q**m
        return tuple(out)

    # Type (n,k,e): total dimension, radical dimension, quotient determinant character.
    @cache
    def hyperplanes(T):
        n, k, e = T
        m = n-k
        out = Counter()
        if k:
            out[n-1, k-1, e] += line[n]-line[m]
        if m:
            v = norms(m, e)
            iso = exact_div(v[0]-1, q-1)
            if iso:
                out[n-1, k+1, e*char(-1)] += iso
            for b in (1, -1):
                count = exact_div(sum(v[a] for a in range(1, q) if char(a) == b), q-1)
                if count:
                    out[n-1, k, e*b] += count
        assert sum(out.values()) == line[n]
        assert all(i > j or (i == j and s == 1) for i, j, s in out)
        return out

    def flat(T):
        n, k, e = T
        return n == k or norms(n-k, e)[0] > 1

    @cache
    def subflats(T):
        n = T[0]
        paths = {T: 1}
        out = {}
        for j in range(1, n+1):
            nxt = Counter()
            for U, a in paths.items():
                for V, b in hyperplanes(U).items():
                    nxt[V] += a*b
            all_counts = {V: exact_div(a, fact[j]) for V, a in nxt.items()}
            assert sum(all_counts.values()) == exact_div(fact[n], fact[j]*fact[n-j])
            out.update((V, a) for V, a in all_counts.items() if flat(V))
            paths = nxt  # Never filter intermediate hyperplane paths.
        return out

    @cache
    def bottom_row(T):
        n = T[0]
        if n == 0:
            return (1,), 1
        f, mu = [0]*(n+1), 0
        for U, count in subflats(T).items():
            j = n-U[0]
            prev, mu_u = bottom_row(U)
            mu -= count*mu_u
            factor = -count*(-1)**j
            for i, v in enumerate(prev):
                for a in range(j+1):
                    f[i+a] += factor*v
        assert f == f[::-1] and f[0] == (-1)**n*mu
        return tuple(f), mu

    for r in (6, 8, 10):
        for e, delta in [(1, 1), (-1, ns)]:
            T = (r, 0, e)
            eps = e*char((-1)**(r//2))
            counts = {T: 1, **subflats(T)}
            points = sum(c for U, c in counts.items() if U[0] == 1)
            assert points == exact_div((q**(r//2-1)+eps)*(q**(r//2)-eps), q-1)
            h = [0]*(r+1)
            for U, count in counts.items():
                j = r-U[0]
                for i, v in enumerate(bottom_row(U)[0]):
                    h[i+j] += count*(-1)**j*v
            assert h.pop() == 0 and h == h[::-1]
            assert h[0] == (-1)**r*bottom_row(T)[1] > 0
            rem, gamma = h.copy(), []
            for i in range((r-1)//2+1):
                v = rem[i]
                gamma.append(v)
                for a in range(r-2*i):
                    rem[i+a] -= v*comb(r-1-2*i, a)
            assert not any(rem)
            p = sp.Poly.from_list(gamma[::-1], t, domain=sp.ZZ)
            sf = p.sqf_part()
            st = sf.sturm()
            V = (variations([s.LC()*(-1)**s.degree() for s in st]),
                 variations([s.nth(0) for s in st]),
                 variations([s.LC() for s in st]))
            neg = V[0]-V[1]
            D = p.discriminant() if r == 6 else None
            print("r q delta eps points | deg sqf V(-inf,0,+inf) | D6:",
                  r, q, delta, eps, points, "|", p.degree(), sf.degree(), V, "|", D)
            if neg != sf.degree():
                print("CANDIDATE", (r,q,delta), "H ascending", h, "G ascending", gamma,
                      "square-free Sturm chain", [s.as_expr() for s in st])
            elif q == 3:
                print("checkpoint G ascending", (r,q,delta), gamma)
            intervals = [ab for ab, mult in sf.intervals(eps=sp.Rational(1,1000))]
            if neg == sf.degree() == p.degree() == (r-1)//2:
                results[r].append((q, delta, p, intervals))

for q in (3, 5, 11, 31, 101):
    test_field(q)

def simple_between(lo, hi):
    for den in range(1, 1001):
        a = sp.ceiling(hi*den)-1
        if a > lo*den:
            return sp.Rational(a, den)
    return (lo+hi)/2

for r, rows in sorted(results.items()):
    d = (r-1)//2
    print("full simple negative gamma root count:", r, len(rows), "of 10")
    if len(rows) != 10:
        continue
    for scaled in (False, True):
        seps = []
        for i in range(d-1):
            lo = max(ab[i][1]/(q if scaled else 1) for q, _, _, ab in rows)
            hi = min(ab[i+1][0]/(q if scaled else 1) for q, _, _, ab in rows)
            if lo >= hi:
                break
            seps.append(simple_between(lo, hi))
        if len(seps) == d-1:
            for q, _, p, _ in rows:
                assert all(sp.sign(p.eval(z*(q if scaled else 1))) == (-1)**(d-i-1)
                           for i, z in enumerate(seps))
            print("common strict separators", r, "for G(q*t)" if scaled else "for G(t)", seps)
```
