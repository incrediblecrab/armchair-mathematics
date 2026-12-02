```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import accumulate
from math import comb
from time import monotonic

try:
    from gmpy2 import mpz as Z, gcd
except ImportError:
    from math import gcd
    Z = int

def exactdiv(a, b):
    v, rem = divmod(a, b)
    assert rem == 0
    return v

def primitive(p):
    c = reduce(gcd, p, 0)
    return [exactdiv(v, c) for v in p]

def variations(signs):
    s = [v for v in signs if v]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    # Descending coefficients. Scale only by positive factors.
    a = primitive(list(map(Z, reversed(g))))
    b = primitive([a[i] * (len(a)-1-i) for i in range(len(a)-1)])
    neginf, zero = [], []
    while True:
        sign = lambda v: int(v > 0) - int(v < 0)
        neginf.append(sign(a[0]) * (-1)**(len(a)-1))
        zero.append(sign(a[-1]))
        if not b:
            return len(g)-len(a), variations(neginf), variations(zero)
        divisor = b if b[0] > 0 else [-v for v in b]
        u = a
        while len(u) >= len(divisor):
            c = gcd(u[0], divisor[0])
            m, n = divisor[0]//c, u[0]//c
            u = ([m*u[i] - n*divisor[i] for i in range(1, len(divisor))]
                 + [m*v for v in u[len(divisor):]])
            while u and u[0] == 0:
                u.pop(0)
        a, b = b, primitive([-v for v in u]) if u else []

def sweep(q, N=32):
    start = monotonic()
    eta_minus = 1 if q % 4 == 1 else -1
    powers = [q**i for i in range(N+1)]
    lines = [(a-1)//(q-1) for a in powers]
    gauss = []
    for n in range(N+1):
        row = [1]
        for j in range(1, n+1):
            row.append(exactdiv(row[-1] * lines[n-j+1], lines[j]))
        gauss.append(row)

    # Type (n,h,e): vector dimension, radical dimension, quadratic
    # character of determinant of the nondegenerate quotient.
    types, hyper, down, points = [], {}, {}, {}
    for n in range(N+1):
        for h in range(n+1):
            m = n-h
            for e in ((1,-1) if m else (1,)):
                t = (n,h,e)
                types.append(t)
                if m == 0:
                    p0 = pp = pm = 0
                elif m % 2:
                    v = e * eta_minus**(m//2) * powers[m//2]
                    p0 = lines[m-1]
                    pp, pm = (powers[m-1]+v)//2, (powers[m-1]-v)//2
                else:
                    v = e * eta_minus**(m//2) * powers[m//2-1]
                    p0 = lines[m-1]+v
                    pp = pm = (powers[m-1]-v)//2
                assert p0+pp+pm == lines[m]
                points[t] = (lines[h]+powers[h]*p0, powers[h]*pp, powers[h]*pm)

                hp = Counter()
                if h:
                    hp[n-1,h-1,e] += lines[h]*powers[m]
                if p0:
                    hp[n-1,h+1,e*eta_minus] += p0
                if pp:
                    hp[n-1,h,e] += pp
                if pm:
                    hp[n-1,h,-e] += pm
                assert sum(hp.values()) == lines[n]
                hyper[t] = hp

                sums = defaultdict(int)
                for u, count in hp.items():
                    for s, mult in down[u].items():
                        sums[s] += count*mult
                row = {s: exactdiv(v, lines[n-s[0]]) for s,v in sums.items()}
                row[t] = 1
                totals = [0]*(n+1)
                for s,c in row.items():
                    totals[s[0]] += c
                assert totals == gauss[n]
                assert tuple(row.get(s,0) for s in ((1,1,1),(1,0,1),(1,0,-1))) == points[t]
                down[t] = row

    def upper_check(T, keep):
        # Independent direction: explicit upper counts and Q H* = R.
        H = {}
        for s in reversed(types):
            if s not in down[T] or not keep[s]:
                continue
            j = T[0]-s[0]
            a = [0]*j + [(-1)**j]
            for u, hu in H.items():
                c = down[u].get(s,0)
                if not c:
                    continue
                gap = u[0]-s[0]
                mult = exactdiv(down[T][u]*c, down[T][s])
                w = (-1)**(gap+1)*mult
                for i,v in enumerate(hu):
                    for k in range(gap+1):
                        a[i+k] += w*v
            if j:
                assert a.pop() == 0
            H[s] = a
        return H[0,0,1]

    hist, cache, raw_by_rank = Counter(), {}, defaultdict(set)
    for mask in (1,2,4,3,5,6,7):  # zero, square, nonsquare are bits 1,2,4
        selected = {t:sum(c for i,c in enumerate(p) if mask & (1<<i))
                    for t,p in points.items()}
        keep = {t:all(selected[t] > selected[u] for u in hyper[t]) for t in types}
        F = {(0,0,1): [1]}
        for t in types[1:]:
            n,h,e = t
            if not keep[t]:
                assert h or n < 7
                continue
            # Reuse lower intervals for every ambient rank: F=Q^{-1}
            # from FQ=I, then H*=FR, which is the solution of QH*=R.
            groups = {}
            for s,c in down[t].items():
                if s not in F:
                    continue
                k = s[0]
                if k not in groups:
                    groups[k] = [0]*(k+1)
                a = groups[k]
                for i,v in enumerate(F[s]):
                    a[i] += c*v
            diff, tail = [0]*(n+2), [0]*(n+1)
            for k,a in groups.items():
                j = n-k
                sign = (-1)**(j+1)
                for i,v in enumerate(a):
                    w = sign*v
                    diff[i] += w
                    diff[i+j+1] -= w
                    tail[i+j] -= w
            f = list(accumulate(diff[:-1]))
            assert f == f[::-1] and min(f) > 0
            F[t] = f
            if h or n < 7:
                continue
            poly = [v+w for v,w in zip(f,tail)]
            assert poly.pop() == 0 and poly == poly[::-1]
            if n == 7:
                assert poly == upper_check(t,keep)
            if mask == 7:
                assert poly[0] == q**comb(n,2)

            g = []
            for i in range((n-1)//2+1):
                g.append(poly[i]-sum(v*comb(n-1-2*k,i-k) for k,v in enumerate(g)))
            assert min(g) >= 0 and g[0] > 0
            while not g[-1]:
                g.pop()
            raw_by_rank[n].add(tuple(g))
            key = tuple(primitive(g))
            if key not in cache:
                cache[key] = sturm(key)
            sf, vl, vr = cache[key]
            hist[len(g)-1,sf,vl,vr] += 1
            if q == 3 and n == 7 and e == 1 and mask == 1:
                trace = Counter()
                for s,c in down[t].items():
                    if s[0] == 2:
                        trace[selected[s]] += c
                missing = [sum(c for s,c in down[t].items() if s[0]==k and not keep[s])
                           for k in range(n+1)]
                print("Singular example:", t, "points", selected[t], "line histogram",
                      sorted(trace.items()), "unspanned by dimension", missing,
                      "gamma ascending", g, "Sturm", (sf,vl,vr), flush=True)
            if sf != vl-vr:
                print("DEFICIT q,r,det-character,mask =", (q,n,e,mask),
                      "points =", selected[t], "H ascending =", poly, "gamma ascending =", g,
                      "square-free degree, V(-inf), V(0) =", (sf,vl,vr), flush=True)
                return False
    assert sum(hist.values()) == (N-6)*14
    print("q =", q, "cases =", sum(hist.values()), "distinct gamma by rank =",
          [len(raw_by_rank[n]) for n in range(7,N+1)], "Sturm histogram (deg,sf,V-,V0):",
          sorted(hist.items()), "seconds =", round(monotonic()-start,2), flush=True)
    return True

for q in (3,5,7,9,11):
    if not sweep(q):
        break
```
