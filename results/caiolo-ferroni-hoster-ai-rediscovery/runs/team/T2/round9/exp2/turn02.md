```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, gcd
from time import monotonic

# Complete vertex-count slices: no upper bounds on either side or clique size.
NMAX = 40
start = monotonic()
W = (factorial(NMAX) * factorial(NMAX-1)).bit_length()
B = 1 << W
MASK = B-1
# H(1) <= 2^(n-2) times the number of maximal chains of the partition
# lattice, by Theorem 4.9 and the descent interpretation of flag h.
# Thus evaluating at B packs every coefficient without carries.

@cache
def S(n,k):
    if k < 0 or k > n:
        return 0
    return int(k == 0) if not n else k*S(n-1,k) + S(n-1,k-1)

@cache
def L(n,h,k):
    if k < 0 or k > n:
        return 0
    return int(k == 0) if not n else (h+k)*L(n-1,h,k) + L(n-1,h,k-1)

@cache
def blocks(a,b,c):
    out = Counter()
    for h in range(c+1):
        s = S(c,h)
        if s:
            for j in range(min(a,b)+1):
                m = s*L(a,h,j)*L(b,h,j)*factorial(j)
                if m:
                    out[h+j] += m
    return tuple(out.items())

@cache
def canon(a,b,c):
    if a == 1:
        a,c = 0,c+1
    if b == 1:
        b,c = 0,c+1
    return min(a,b),max(a,b),c

def graphs(n):
    yield 0,0,n
    for b in range(2,n):
        yield 0,b,n-b
    for a in range(2,n//2+1):
        for b in range(a,n-a+1):
            yield a,b,n-a-b

P = {(0,0,1):1}

def compute(a,b,c):
    n = a+b+c
    rows = [0]*n
    for i in range(a+1):
        ai = comb(a,i)
        for j in range(b+1):
            factor = ai*comb(b,j)
            for k,v in blocks(a-i,b-j,c):
                q = i+j+k
                if q < n:
                    rows[q] += (factor*v)*P[canon(i,j,k)]
    assert rows[1] == 1
    y = (1 if n%2 else -1)*(MASK << (W*(n-1)))
    for q in range(1,n):
        d = n-q
        term = (rows[q] << (W*(d+1))) - rows[q]
        y += term if d%2 else -term
    packed, remainder = divmod(y,MASK)
    assert remainder == 0 and 0 < packed < (1 << (W*(n-1)))
    P[a,b,c] = packed
    f = tuple((packed >> (W*j)) & MASK for j in range(n-1))
    linear = sum(S(a,j)*(-1)**(c+j-1)*factorial(c+j-1)*(-c-j)**b
                 for j in range(a+1) if c+j)
    assert f == f[::-1] and f[0] == (-1)**(n-1)*linear
    p = n-2
    g = []
    for j in range(p//2+1):
        g.append(f[j]-sum(g[k]*comb(p-2*k,j-k) for k in range(j)))
    assert all(v > 0 for v in g)
    return f,tuple(g)

def primitive(p):
    d = gcd(*p)
    return [v//d for v in p]

def negrem(p,q):
    a = list(p)
    lead = q[-1]
    while len(a) >= len(q):
        shift = len(a)-len(q)
        s = a[-1] if lead > 0 else -a[-1]
        a = [v*abs(lead) for v in a]
        for j,v in enumerate(q):
            a[j+shift] -= s*v
        while a and not a[-1]:
            a.pop()
        if a:
            a = primitive(a)
    return [-v for v in a]

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    if len(g) == 1:
        return 0,0,0
    seq = [primitive(g),primitive([i*g[i] for i in range(1,len(g))])]
    while len(seq[-1]) > 1:
        r = negrem(seq[-2],seq[-1])
        if not r:
            import sympy as sp
            z = sp.Symbol("z")
            sq = sp.Poly.from_list(list(reversed(g)),z,domain=sp.ZZ).sqf_part()
            return sturm(tuple(map(int,reversed(sq.all_coeffs()))))
        seq.append(r)
    return (len(g)-1,
            variations(q[-1]*(-1)**(len(q)-1) for q in seq),
            variations(q[0] for q in seq))

def sign_at(g,t):
    # Sign at -t, with t a positive dyadic rational.
    u,shift = t.numerator,t.denominator.bit_length()-1
    y = g[-1]
    for j,v in enumerate(reversed(g[:-1]),1):
        y = (v << (shift*j))-u*y
    return (y > 0)-(y < 0)

def common_cuts(gs,n):
    m = len(gs[0])-1
    cuts = []
    if m <= 1:
        return cuts
    for e in range(-n-14,9):
        for j in range(16,32):
            t = Fraction(j << max(e,0), 1 << max(-e,0))
            target = (-1)**(len(cuts)+1)
            if all(sign_at(g,t)==target for g in gs):
                cuts.append(t)
                if len(cuts) == m-1:
                    return cuts
    return None

def run():
    tested = tested_box = distinct = repeated = 0
    hist = Counter()
    shared = []
    for n in range(2,NMAX+1):
        gs = {}
        for a,b,c in graphs(n):
            f,g = compute(a,b,c)
            if a < 2:
                continue
            if g not in gs:
                gs[g] = sturm(g)
            d,vm,vz = gs[g]
            if vm-vz != d:
                print("DEFICIT", (a,b,c), "H ascending", f, "gamma",g,
                      "sqf degree, V(-inf), V(0)",(d,vm,vz),flush=True)
                return
            repeated += int(d != len(g)-1)
            hist[d,vm,vz] += 1
            tested += 1
            tested_box += int(a <= 8 and b <= 18 and c <= 4)
        distinct += len(gs)
        if gs:
            cuts = common_cuts(list(gs),n)
            if cuts is not None:
                shared.append(n)
            print("N",n,"slice distinct",len(gs),"total",tested,"box",tested_box,
                  "common cuts",cuts is not None,"elapsed sec",int(monotonic()-start),
                  flush=True)
            if n in (16,30,NMAX) and cuts is not None:
                print("strict cuts t for gamma(-t):", ",".join(map(str,cuts)),flush=True)
        if monotonic()-start > 210:
            break
    print("last complete N",n,"tested",tested,"distinct within slices",distinct,
          "repeated",repeated,"Sturm histogram",sorted(hist.items()),
          "complete slices with common cuts",shared,flush=True)

run()
```
