```python
from math import comb, gcd
from functools import cache
from collections import Counter
from time import monotonic

@cache
def column(b, h):
    return comb(b+h, h), (comb(b+h-1, h-1) if h else 0)

def det(A, B, C):
    a, u = A
    b, v = B
    c, w = C
    return a*b*c - a*v*w - u*b*w - u*v*c - 2*u*v*w

def prefix(p):
    terms = []
    for u in range(p+1):
        for v in range(p-u+1):
            w = p-u-v
            n = det(column(2*u+1, p-u), column(2*v, p-v), column(2*w, p-w))
            assert n >= 0
            if n:
                terms.append((u, v, w, n))
    assert sum(a[3] for a in terms) == comb(4*p, 2*p)//(2*p+1)
    return terms

def slice_columns(terms, p, q, i):
    d = p+q-i
    S, star, path = ([0]*(d+1) for _ in range(3))
    for u, v, w, n in terms:
        A = column(2*i, u+q+1-i)
        for j in range(max(0, d-w-q), min(d, v+q)+1):
            c = det(A, column(2*j+1, v+q-j),
                    column(2*(d-j)+1, w+q-d+j))
            assert c >= 0
            S[j] += n*c
            if v == p:
                assert n == 1
                star[j] = c
            elif w == p:
                assert n == 1
                path[j] = c
    assert star == path[::-1] and any(star)
    assert S == S[::-1] and any(S)
    return S, star, path

def sgn(a):
    return (a > 0) - (a < 0)

def primitive(a):
    g = gcd(*a)
    return [v//g for v in a] if g > 1 else a

def variations(signs):
    s = [v for v in signs if v]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(ascending):
    # Descending coefficients internally; all normalizing scalars are positive.
    a = primitive(ascending[::-1])
    n = len(a)-1
    b = primitive([a[j]*(n-j) for j in range(n)])
    minus, zero, plus = [], [], []
    while a:
        lc = sgn(a[0])
        minus.append((-1)**((len(a)-1) % 2)*lc)
        zero.append(sgn(a[-1]))
        plus.append(lc)
        last_degree = len(a)-1
        if not b:
            break
        r = a
        while len(r) >= len(b):
            g = gcd(r[0], b[0])
            m, c = abs(b[0])//g, sgn(b[0])*(r[0]//g)
            r = ([m*r[j]-c*b[j] for j in range(1, len(b))]
                 + [m*x for x in r[len(b):]])
            while r and not r[0]:
                r.pop(0)
        a, b = b, primitive([-x for x in r])
    return variations(minus), variations(zero), variations(plus), last_degree

def profile(S):
    d = len(S)-1
    k = next(j for j, a in enumerate(S) if a)
    gamma = []
    for j in range(d//2+1):
        gamma.append(S[j]-sum(c*comb(d-2*h, j-h) for h, c in enumerate(gamma)))
    while not gamma[-1]:
        gamma.pop()
    l = len(gamma)-1
    assert gamma[k] and not any(gamma[:k]) and sum(S) > 0
    vm, vz, vp, gdeg = sturm(gamma[k:])
    # S has k zeros at 0 and d-2*l at -1, with multiplicity.
    # Each distinct negative root of Gamma gives two distinct negative roots
    # of S. Gamma(1/4) != 0 since S(1)>0; S has no positive real root.
    neg = 2*(vm-vz) + int(d > 2*l)
    real = neg + int(k > 0)
    sfdeg = 2*(l-k-gdeg) + int(k > 0) + int(d > 2*l)
    return d-k, sfdeg, real, neg, (k, d-2*l), (vm, vz, vp, gdeg)

def search():
    start = monotonic()
    stats = Counter()
    groups = {}
    seen_ext_failure = False
    worst = (-1, None)
    for p in range(4, 41):
        terms = prefix(p)
        for q in sorted({1, p//4, p}):
            if 2*p+2*q+1 <= 12:
                continue
            stats["words"] += 1
            for i in (0, q):
                S, A, B = slice_columns(terms, p, q, i)
                full = profile(S)
                da, sf, real, neg, mult, sv = full
                if real < sf:
                    vm, vz, vp, g = sturm(S[:da+1])
                    assert vm-vp == real and da-g == sf
                    print("COUNTEREXAMPLE: word, i, ascending S, direct Sturm "
                          "(V(-inf),V(0),V(+inf),deg gcd):",
                          (2*p, 2*q+1), i, S, (vm, vz, vp, g), flush=True)
                    return
                stats.update({"slices":1, "actual_degrees":da, "distinct_negative":neg,
                              "simple_negative_slices":int(da == neg),
                              "simple_minus_one":int(mult[1] == 1)})
                tag = ("1" if q == 1 else "p" if q == p else "p//4",
                       "0" if i == 0 else "q")
                row = groups.setdefault(tag, Counter())
                row.update({"slices":1, "negative_roots":neg})
                E = [a+b for a,b in zip(A,B)]
                ext = profile(E)
                deficit = ext[1]-ext[2]
                row["extreme_sum_nonreal"] += int(deficit > 0)
                if deficit > worst[0]:
                    worst = deficit, (p, q, i, ext)
                if deficit and not seen_ext_failure:
                    seen_ext_failure = True
                    print("First nonreal extreme-only sum: (p,q,i), ascending star, "
                          "path, full S, direct Sturm(full), direct Sturm(star+path):",
                          (p,q,i), A, B, S, sturm(S[:da+1]),
                          sturm(E[:ext[0]+1]), flush=True)
                if p == 40 and q == 40:
                    print("Largest word", (2*p,2*q+1), "i", i, "full profile", full,
                          "extreme-only profile", ext, "S[0], S(1)", S[0], sum(S),
                          flush=True)
        if p in (12, 24, 32):
            print("Through p =", p, dict(stats), "seconds", round(monotonic()-start,1),
                  flush=True)
    print("TOTAL", dict(stats))
    print("BY (q rule, i rule); overlaps assigned to q=1:")
    for tag in sorted(groups):
        print(tag, dict(groups[tag]))
    print("Largest distinct-nonreal-root deficit of extreme sum:", worst)

search()
```
