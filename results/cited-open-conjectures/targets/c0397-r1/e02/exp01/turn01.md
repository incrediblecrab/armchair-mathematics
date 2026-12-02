```python
from fractions import Fraction as F
from math import comb
from time import monotonic
from sympy import Poly, symbols

start = monotonic()
x = symbols("x")

def U(m, p):
    b = [0] * (len(p) + 1)
    for j, a in enumerate(p):
        b[j] += (j + 1) * a
        b[j+1] += (m - j) * a
    return b

def add(p, q):
    b = [0] * max(len(p), len(q))
    for j, a in enumerate(p): b[j] += a
    for j, a in enumerate(q): b[j] += a
    return b

def deriv(p):
    return [j*p[j] for j in range(1, len(p))]

def poly(p):
    return Poly.from_list(p[::-1], x, domain="ZZ")

def gcddeg(p, q):
    # A degree-preserving coprime reduction certifies coprimality over Q.
    for prime in (65537, 1000000007):
        a, b = [v % prime for v in p], [v % prime for v in q]
        if not a[-1] or not b[-1]: continue
        while len(b) > 1:
            inv = pow(b[-1], -1, prime)
            while len(a) >= len(b):
                c, off = a[-1]*inv % prime, len(a)-len(b)
                for j, v in enumerate(b):
                    a[off+j] = (a[off+j] - c*v) % prime
                while a and not a[-1]: a.pop()
            a, b = b, a
        if b: return 0
    return poly(p).gcd(poly(q)).degree()

def sign(p, t):
    # All endpoints are dyadic. Evaluate denominator^degree * P(t).
    n, h = t.numerator, t.denominator.bit_length()-1
    v, shift = p[-1], 0
    for c in reversed(p[:-1]):
        shift += h
        v = n*v + (c << shift)
    return (v > 0) - (v < 0)

def shrink(p, interval):
    a, b, sa = interval
    c = (a+b)/2
    sc = sign(p, c)
    if not sc: return ((a+c)/2, (c+b)/2, sa)
    return (c, b, sa) if sc == sa else (a, c, sa)

def isolate(p):
    d, dp = len(p)-1, deriv(p)
    # Enclose all root moduli using the adjacent coefficient ratios.
    exps = [a.bit_length()-b.bit_length() for a,b in zip(p,p[1:])]
    lo, hi = min(exps)-2, max(exps)+2
    for mesh in (4, 8, 16, 32, 64):
        grid = [-F(2)**hi]
        for e in range(hi-1, lo-1, -1):
            step = F(2)**e / mesh
            grid.extend(-j*step for j in range(2*mesh-1, mesh-1, -1))
        grid.append(F(0))
        nodes = [(q, s) for q in grid if (s := sign(p,q))]
        I = [(a,b,sa) for (a,sa),(b,sb) in zip(nodes,nodes[1:]) if sa != sb]
        if len(I) == d: break
    else:
        P = poly(p).sqf_part()
        print("FALLBACK: degree, square-free degree, negative root count:",
              d, P.degree(), P.count_roots(-float("inf"), 0), flush=True)
        raise ArithmeticError("grid did not isolate the full degree")
    # Local Sturm chains (P,P'). Opposite P' signs across every gap
    # force all d-1 derivative roots into the gaps, none into the brackets.
    for j, interval in enumerate(I):
        while True:
            a,b,sa = interval
            if sign(dp,a) == sign(dp,b) == -sa: break
            interval = shrink(p,interval)
        I[j] = interval
    assert all(v[2] == -w[2] and v[1] < w[0] for v,w in zip(I,I[1:]))
    return I

def compare(p, I, q, J):
    assert gcddeg(p,q) == 0, "shared root; use exact gcd before comparing"
    while True:
        both = sorted([(a,b,0,j) for j,(a,b,_) in enumerate(I)] +
                      [(a,b,1,j) for j,(a,b,_) in enumerate(J)])
        overlaps = set()
        for v,w in zip(both,both[1:]):
            if v[1] > w[0]:
                overlaps.update((v[2:], w[2:]))
        if not overlaps: break
        for tag,j in overlaps:
            B,h = (I,p) if tag == 0 else (J,q)
            B[j] = shrink(h,B[j])
    return tuple(v[2] for v in both) == tuple(j % 2 for j in range(len(both)))

N = 128
prev = [[1]*(N+1)]
row = [[1,1],[1]]
npol = nroot = ncentral = centralroots = npairs = 0
failures = []
for k in range(1,65):
    cur = []
    for i in range(k+1):
        a = [0]*(N+1)
        for n in range(1,N+1):
            a[n] = (a[n-1] + (n*n*prev[i][n] if i<k else 0)
                    + (n*prev[i-1][n] if i else 0))
        cur.append(a)
    prev = cur
    if k > 1:
        old = row
        row = []
        for i in range(k+1):
            m = 3*(k-1)-i
            row.append(U(m+1, add(old[i-1] if i else [],
                                  U(m,old[i]) if i<k else [])))
    if k < 16: continue
    c = k//2
    brackets = {}
    for i in range(c-2,c+3):
        p, d, h = row[i], 2*k-i-1, 3*k-i+1
        weights = [(-1)**t * comb(h,t) for t in range(d+2)]
        exact = [sum(weights[t]*cur[i][j+1-t] for t in range(j+2))
                 for j in range(d+1)]
        assert p == exact and len(p) == d+1 and min(p)>0, (k,i)
        assert gcddeg(p,deriv(p)) == 0, ("repeated root",k,i)
        brackets[i] = isolate(p)
        npol += 1
        nroot += d
        if abs(i-c) <= 1:
            ncentral += 1
            centralroots += d
    for i in range(c-2,c+2):
        ok = compare(row[i],brackets[i],row[i+1],brackets[i+1])
        npairs += 1
        if not ok:
            failures.append((k,i,len(brackets[i]),len(brackets[i+1])))
    if k in (16,32,48,64):
        print("through k =",k,"polynomials",npol,"pairs",npairs,
              "alternation failures",failures,"seconds",round(monotonic()-start,1),
              flush=True)
print("central polynomials / negative roots:",ncentral,centralroots)
print("with neighbors / negative roots:",npol,nroot)
print("strictly interlacing / tested:",npairs-len(failures),npairs)
print("failures (k,i,exact negative counts):",failures)
```
