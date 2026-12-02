```python
from itertools import accumulate
from math import comb, factorial
from time import monotonic

N = 512
pascal = [[1]]
for n in range(1, N + 1):
    p = pascal[-1]
    pascal.append([1] + [a+b for a, b in zip(p, p[1:])] + [1])

S = [[1]]
for n in range(1, 21):
    p = S[-1] + [0]
    S.append([0] + [p[b-1] + b*p[b] for b in range(1, n+1)])

def direct_row(n, c, previous):
    # Sum the sign-twisted reverse characteristic kernel over b-block flats.
    h = [0]*(n-1)
    for b in range(1, n):
        q = 0
        for j in range(n-b):
            k = n-j
            a = (-1)**(k-b) * c[k] * S[k][b]
            q -= a  # coefficient j after exact division by x-1
            for i, v in enumerate(previous[b]):
                h[i+j] += q*v
        assert q == c[b]
    return h

def sign_at(g, rev, m, k):
    # Evaluate at -m/2^k. Working at absolute argument <=1 makes the
    # accumulated error from integer floors strictly less than the degree.
    q = 1 << k
    d = len(g)-1
    if m <= q:
        a = rev[0]
        for v in rev[1:]:
            a = v + ((-m*a) >> k)
        direction = 1
    else:
        a = g[0]
        for v in g[1:]:
            a = v + ((-q*a) // m)
        direction = (-1)**d
    if abs(a) > d:
        return direction * ((a > 0) - (a < 0))
    a = rev[0]
    for j, v in enumerate(rev[1:], 1):
        a = (v << (k*j)) - m*a
    return (a > 0) - (a < 0)

def certify(g):
    rev = g[::-1]
    d = len(g)-1
    ratios = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    cache = {}
    for resolution in (0, 2, 4, 6, 8, 10):
        last_sign = 1
        count = 0
        for e in range(min(ratios)-2, max(ratios)+3):
            s = max(0, resolution - ((1+abs(e)).bit_length()-1))
            for u in range(1 << s, 2 << s):
                m, k = u << max(0, e-s), max(0, s-e)
                if k:
                    shift = min(k, (m & -m).bit_length()-1)
                    m, k = m >> shift, k-shift
                key = (m,k)
                if key not in cache:
                    cache[key] = sign_at(g, rev, m, k)
                v = cache[key]
                if v and v != last_sign:
                    count += 1
                    last_sign = v
                    if count == d:
                        return True
        if count + (last_sign != (-1)**d) == d:
            return True
    return False

def sturm(g):
    from sympy import Poly, symbols, ZZ
    q = Poly.from_list(g[::-1], symbols("z"), domain=ZZ).sqf_part()
    a, b = q, q.diff()
    seq = [a,b]
    while b.degree() > 0:
        k = a.degree()-b.degree()+1
        r = a.prem(b)
        if b.LC() > 0 or k % 2 == 0:
            r = -r
        r = r.primitive()[1]
        assert not r.is_zero
        seq.append(r)
        a,b = b,r
    def variations(values):
        signs = [v > 0 for v in values if v != 0]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return (q.degree(), variations([p.LC()*(-1)**p.degree() for p in seq]),
            variations([p.TC() for p in seq]))

T = [None, [1]]
direct = [None, [1]]
c = [0,1]
start = monotonic()
last, total, repeated = 8, 0, []
for n in range(2, N+1):
    c = [0] + [c[b-1] + (n-1)*c[b] for b in range(1,n)] + [1]
    delta = [0]*n
    h = [0]*(n-1)
    for b in range(1,n):
        w = c[b]
        d = n-b
        for j,v in enumerate(T[b]):
            a = w*v
            h[j] += a
            if d >= 2:
                delta[j+1] += a
                delta[j+d] -= a
    t = list(accumulate(delta))[:-1]
    T.append(t)
    h = [a+b for a,b in zip(h,t)]
    if n <= 20:
        direct.append(direct_row(n,c,direct))
        assert direct[n] == h
        if n == 20:
            print("Independent incidence-kernel computation agrees through n=20.", flush=True)
    if n < 9:
        continue
    D = n-2
    assert h == h[::-1] and h[0] == factorial(n-1)
    g = []
    for j in range(D//2+1):
        g.append(h[j] - sum(v*pascal[D-2*i][j-i] for i,v in enumerate(g)))
    assert min(g) > 0
    count = len(g)-1
    if not certify(g):
        deg, left, right = sturm(g)
        print("Sturm n, squarefree degree, V(-inf), V(0):", n, deg, left, right, flush=True)
        if left-right < deg:
            print("COUNTEREXAMPLE n =", n, "G ascending =", g, flush=True)
            break
        count = left-right
        if deg != len(g)-1:
            repeated.append(n)
    last, total = n, total+count
    if n % 50 == 0:
        print("Through", n, "cumulative distinct negative gamma roots", total,
              "elapsed", round(monotonic()-start,1), flush=True)
    if monotonic()-start > 215:
        break
print("Certified n=9 through", last, "total distinct negative gamma roots", total,
      "rows with repeated roots", repeated)
```
