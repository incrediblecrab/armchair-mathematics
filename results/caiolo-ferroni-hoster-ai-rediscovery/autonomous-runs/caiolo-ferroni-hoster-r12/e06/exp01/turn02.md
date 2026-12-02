```python
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, gcd
from time import monotonic
import sympy as sp

N = 72
fac = [factorial(i) for i in range(N+1)]
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]
bits = fac[N].bit_length() + N + 1
X = 1 << bits
mask = X - 1

# Pack ordinary H coefficients instead of gamma coefficients: multiplication
# by (1+x+...+x^k) then needs just two shifts and one shared exact division.
def step(b, final):
    n = sum(b)
    length = len(b)
    L, ways, numerator = 0, 1, 0
    for i in range(length-1, -1, -1):
        a = b[i]
        L += a
        if a != 1:
            ways *= a*(fac[L-1]//fac[L-a])
        k = length-i
        v = C[n][L]*ways*aug(b[:i])
        term = (v << ((k+1-final)*bits)) - v
        numerator += term if k & 1 else -term
    v, rem = divmod(numerator, mask)
    assert not rem and v > 0
    return v

@lru_cache(None)
def aug(b):
    return step(b, False) if b else 1

def gamma(b):
    v = step(b, True)
    s = len(b)-1
    h = []
    for _ in range(s+1):
        h.append(v & mask)
        v >>= bits
    assert not v and h == h[::-1]
    d = s//2
    g = []
    for j in range(d+1):
        a = h[j]
        g.append(a)
        for k in range(j+1, d+1):
            h[k] -= a*C[s-2*j][k-j]
    assert min(g) > 0 and sum(g) <= fac[sum(b)]
    return tuple(g)

def profiles(r):
    yield (1,)*(r-1)+(5,)
    for a,z in ((2,4),(3,3)):
        for i in range(r-1):
            b = [1]*(r-1)+[z]
            b[i] = a
            yield tuple(b)
    for i,j in combinations(range(r-1),2):
        b = [1]*(r-1)+[3]
        b[i] = b[j] = 2
        yield tuple(b)

def sgn(g, p, k):
    # Sign at p / 2^k, using integer arithmetic throughout.
    h, shift = g[-1], 0
    for a in reversed(g[:-1]):
        shift += k
        h = h*p + (a << shift)
    return (h > 0) - (h < 0)

def value_sign(g,y):
    return sgn(g, y.numerator, y.denominator.bit_length()-1)

def pow2(e):
    return Q(1<<e) if e >= 0 else Q(1,1<<-e)

def initial_isolation(g):
    d = len(g)-1
    exps = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    # Enestrom-Kakeya bounds; refine the mantissa mesh until the degree
    # itself certifies that each sign-change interval contains one root.
    lo, hi = min(exps)-2, max(exps)+2
    for q in range(10):
        M = 1 << q
        roots = []
        prev, ps = Q(0), 1
        for e in range(lo,hi+1):
            for m in range(M):
                y = -pow2(e-q)*(M+m)
                s = value_sign(g,y)
                if s == 0:
                    roots.append((y,y))
                elif s*ps < 0:
                    roots.append((y,prev))
                prev, ps = y,s
        if len(roots) == d:
            return roots[::-1]
    t = sp.Symbol("t")
    P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ)
    intervals = P.intervals(eps=sp.Rational(1,2**(2*N)))
    if len(intervals) != d or any(m != 1 or a >= 0 or b > 0 for (a,b),m in intervals):
        raise ValueError(("individual failure",g,intervals))
    # Re-enclose non-dyadic SymPy endpoints by dyadics, maintaining a
    # strict sign bracket. Exact rational roots need no refinement.
    out = []
    for (a,b),_ in intervals:
        if a == b:
            out.append((Q(a),Q(a)))
            continue
        k = 2*N
        while True:
            l = Q(int(sp.floor(a*(1<<k))),1<<k)
            h = Q(int(sp.ceiling(b*(1<<k))),1<<k)
            if value_sign(g,l)*value_sign(g,h) < 0 and (not out or l > out[-1][1]):
                break
            k *= 2
        out.append((l,h))
    return out

def refine(g, intervals, steps):
    ans = []
    for l,h in intervals:
        if l != h:
            sl = value_sign(g,l)
            assert sl*value_sign(g,h) == -1
            for _ in range(steps):
                m = (l+h)/2
                sm = value_sign(g,m)
                if sm == 0:
                    l = h = m
                    break
                if sm == sl:
                    l = m
                else:
                    h = m
        ans.append((l,h))
    return ans

def middle(l,h):
    den = 1
    while (h-l)*den < 2:
        den <<= 1
    y = Q(round((l+h)*den/2),den)
    assert l < y < h
    return y

def certify(rows):
    d = len(rows[0][1])-1
    active = {}
    ix = 0
    while True:
        active[ix] = refine(rows[ix][1],initial_isolation(rows[ix][1]),9)
        for attempt in range(8):
            bounds = [(max(v[j][1] for v in active.values()),
                       min(v[j+1][0] for v in active.values())) for j in range(d-1)]
            if all(l < h for l,h in bounds):
                break
            for j in range(d-1):
                a = max(active, key=lambda a: active[a][j][0])
                b = min(active, key=lambda b: active[b][j+1][1])
                if active[a][j][0] > active[b][j+1][1]:
                    return None, ("incompatible", j, rows[a][0],active[a][j],
                                  rows[b][0],active[b][j+1])
            active = {i:refine(rows[i][1],v,16) for i,v in active.items()}
        else:
            return None, ("unresolved touching bounds",bounds)
        sep = [middle(l,h) for l,h in bounds]
        tests = [(y.numerator,y.denominator.bit_length()-1,(-1)**(d-j-1))
                 for j,y in enumerate(sep)]
        ix = next((i for i,(_,g) in enumerate(rows)
                   if any(sgn(g,p,k) != want for p,k,want in tests)),None)
        if ix is None:
            return sep, len(active)
        assert ix not in active

start = monotonic()
assert gamma((1,1,1,1,5)) == (8400,127800,71400)
assert gamma((2,1,1,1,4)) == (2688,91008,89088)
total = 5436
for n in range(36,N+1):
    r = n-4
    rows = []
    for b in profiles(r):
        g = gamma(b)
        if b[-1] == 5:
            assert g[0] == fac[5]*comb(n-1,r-1)
        c = gcd(*g)
        rows.append((b,tuple(a//c for a in g)))
    assert len(rows) == comb(r+1,2)
    sep,info = certify(rows)
    if sep is None:
        print("STOP",n,info,flush=True)
        break
    total += len(rows)
    print("PASS",n,"degree",(r-1)//2,"profiles",len(rows),"isolated",info,
          "cumulative",total,"seconds",round(monotonic()-start,2),flush=True)
    if n in (36,48,60,N):
        print("separators",n,tuple(map(str,sep)),flush=True)
    if monotonic()-start > 215:
        break
```
