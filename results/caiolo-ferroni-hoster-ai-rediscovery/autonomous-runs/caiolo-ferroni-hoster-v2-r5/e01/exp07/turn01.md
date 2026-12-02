```python
from math import comb, factorial, gcd
from itertools import accumulate
from time import monotonic

# Coefficients are in ascending order. Theorem 4.1 on the partition lattice.
def complete_graph_gammas(N):
    T = [None, [1]]
    c = [0, 1]
    for n in range(2, N + 1):
        c = [0] + [c[k-1] + (n-1)*c[k] for k in range(1, n)] + [1]
        h, diff = [0]*(n-1), [0]*n
        for k in range(1, n):
            d, w = n-k, c[k]
            for i, a in enumerate(T[k]):
                v = w*a
                h[i] += v
                diff[i+1] += v
                diff[i+d] -= v
        tn = list(accumulate(diff))
        assert tn.pop() == 0
        T.append(tn)
        h = [a+b for a, b in zip(h, tn)]
        D = n-2
        assert h == h[::-1] and h[0] == factorial(n-1)
        g = []
        for j in range(D//2 + 1):
            g.append(h[j] - sum(a*comb(D-2*i, j-i) for i, a in enumerate(g)))
        while g[-1] == 0:
            g.pop()
        yield n, g

def primitive(p):
    content = gcd(*p)
    return [v//content for v in p]

def sturm(p):
    s = [primitive(p), primitive([i*p[i] for i in range(1, len(p))])]
    while len(s[-1]) > 1:
        a, b = s[-2][:], s[-1]
        lc = abs(b[-1])
        while len(a) >= len(b):
            shift = len(a)-len(b)
            m = a[-1] if b[-1] > 0 else -a[-1]
            a = [lc*v for v in a[:-1]]
            for j in range(len(b)-1):
                a[shift+j] -= m*b[j]
            while a and a[-1] == 0:
                a.pop()
        if not a:
            break
        s.append(primitive([-v for v in a]))
    return s

def squarefree_sturm(g):
    s = sturm(g)
    if len(s[-1]) == 1:
        return g, s
    from sympy import Poly, symbols, ZZ
    t = symbols("t")
    p = Poly.from_list(g[::-1], t, domain=ZZ)
    q = [int(a) for a in reversed(p.sqf_part().all_coeffs())]
    return q, sturm(q)

def signs(values):
    return ''.join('+' if a > 0 else '-' if a < 0 else '0' for a in values)

def variations(s):
    s = s.replace('0', '')
    return sum(a != b for a, b in zip(s, s[1:]))

start = monotonic()
passed = []
regular = True
for n, g in complete_graph_gammas(100):
    if n == 8:
        assert g == [5040, 147518, 416724, 85680]
    if n < 9:
        continue
    q, s = squarefree_sturm(g)
    minus_inf = signs(p[-1] * (-1)**(len(p)-1) for p in s)
    zero = signs(p[0] for p in s)
    count = variations(minus_inf) - variations(zero)
    d = len(q)-1
    if n in (9, 10) or count != d:
        print("n =", n, "G ascending =", g, "degree(Q) =", d,
              "Sturm(-inf,0) =", (minus_inf, zero), "count =", count, flush=True)
    if count != d:
        break
    passed.append((n, d, count))
    regular &= (d == len(g)-1 == (n-2)//2 and zero == '+'*(d+1)
                and minus_inf == ''.join('-' if j % 2 else '+' for j in range(d, -1, -1)))
    if n % 10 == 0:
        print("through", n, "degree/count", (d, count), "seconds", round(monotonic()-start, 2), flush=True)
    if monotonic()-start > 180:
        break
print("passed range:", (passed[0][0], passed[-1][0]) if passed else None,
      "number of cases:", len(passed), "sum of counts:", sum(v for _, _, v in passed),
      "all squarefree, full gamma degree, alternating/all-positive endpoint lists:", regular)
```
