```python
from functools import cache
from math import comb, gcd
from fractions import Fraction
from collections import Counter

ad, bd = (0, 0, 1, 2), (0, 1, 1, 2)
allowed = ((0, 1, 2, 3), (1, 3), (2, 3), (3,))

@cache
def gaussian(n, k, p):
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, p) + p**k * gaussian(n-1, k, p)

@cache
def lift(n, u, U, t, p):
    return gaussian(n-u, U-u, p) * p**((2-t)*(U-u))

@cache
def layout(a, b):
    states = sorted(((u+v+bd[t], u, v, t) for t in range(4)
                     for u in range(a-1) for v in range(b-1)
                     if t != 1 or v > 0), reverse=True)
    rows = []
    for i, (rank, u, v, t) in enumerate(states):
        row = []
        for j in range(1, i):
            R, U, V, T = states[j]
            if R > rank and U >= u and V >= v and T in allowed[t]:
                row.append((j, R-rank, U, V, T))
        rows.append(row)
    return states, rows

def gamma(a, b, q, Q):
    r = a+b-2
    states, rows = layout(a, b)
    H = [[1]]
    for (rank, u, v, t), row in zip(states[1:], rows[1:]):
        c = r-rank
        h = [(-1)**(c+1)] + [0]*c
        for j, d, U, V, T in row:
            dirs = (Q-q if T == 1 else q+1) if t == 0 and T in (1, 2) else 1
            if dirs:
                w = dirs * lift(a-2,u,U,ad[T],q) * lift(b-2,v,V,bd[T],Q)
                if d % 2 == 0:
                    w = -w
                for k, z in enumerate(H[j]):
                    term = w*z
                    h[k] += term
                    h[k+d+1] -= term
        for k in range(1, c):
            h[k] += h[k-1]
        h.pop()
        assert h == h[::-1]
        H.append(h)
    h = H[-1]
    assert h[0] == q**(comb(a,2)-1)*Q**comb(b-1,2)*(Q**(b-1)-Q+q)
    g = []
    for k in range((r-1)//2+1):
        g.append(h[k]-sum(g[i]*comb(r-1-2*i,k-i) for i in range(k)))
    assert min(g) > 0
    return g

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p]

def sturm(g):
    p = primitive(g[:])
    seq = [p, primitive([i*p[i] for i in range(1,len(p))])]
    while seq[-1]:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            lc, m = a[-1], abs(b[-1])
            k = lc if b[-1] > 0 else -lc
            a = [m*v for v in a]
            for i, v in enumerate(b):
                a[shift+i] -= k*v
            a = primitive(a)
        seq.append([-v for v in a])
    seq.pop()
    def variations(values):
        s = [v > 0 for v in values if v]
        return sum(x != y for x,y in zip(s,s[1:]))
    return (variations([s[-1]*(-1)**(len(s)-1) for s in seq]),
            variations([s[0] for s in seq]), len(seq[-1])-1)

def at_negative_rational(g, n, d):
    f = Fraction(n, d)
    n, d = f.numerator, f.denominator
    z, power = g[-1], 1
    for v in reversed(g[:-1]):
        power *= d
        z = -n*z + v*power
    return z

pairs = [(2,2),(2,3),(2,16),(2,65536),(3,3),(3,81),(4,65536),
         (16,16),(16,256),(256,256),(256,65536),(65536,65536)]
for r in (10,11,12,13,14,15,16,17,19,21,25):
    splits = list(range(3,r)) if r <= 17 else sorted({3,4,(r+1)//2,(r+3)//2,r-2,r-1})
    counts, weak, signs, worst = Counter(), 0, 0, None
    for a in splits:
        b = r+2-a
        for q,Q in pairs:
            g = gamma(a,b,q,Q)
            d = len(g)-1
            V = sturm(g)
            counts[V] += 1
            if V != (d,0,0):
                print("INSPECT (a,b,q,Q), gamma, Sturm V(-inf),V(0),gcd degree:",
                      (a,b,q,Q),g,V,flush=True)
                raise SystemExit
            ratios = [Fraction(g[j]**2,g[j-1]*g[j+1]) for j in range(1,d)]
            if min(ratios) <= 4:
                weak += 1
            m = min(ratios)
            if worst is None or m < worst[0]:
                worst = (m,a,b,q,Q,1+ratios.index(m))
            # Test a possible stronger all-parameter certificate once the
            # factor-4 inequality breaks: ordered separators 2*g[j-1]/g[j].
            if min(ratios) > 1 and all(
                (-1)**j * at_negative_rational(g,2*g[j-1],g[j]) > 0
                for j in range(1,d)
            ):
                signs += 1
    w,*where = worst
    print("rank",r,"splits",splits,"Sturm",dict(counts),
          "factor-4 test inconclusive",weak,"ratio-separator passes",signs,
          "floor(1000*min_ratio)",int(1000*w),"at a,b,q,Q,j",where,flush=True)
    layout.cache_clear()
```
