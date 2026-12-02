```python
from collections import Counter, defaultdict
from functools import cache
from math import comb
from time import monotonic
import sympy as sp

start = monotonic()
r = 9
s = r - 1
full = (1 << r) - 1

def rot(D, j):
    return ((D << j) | (D >> (r-j))) & full

canon = [min(rot(D, j) for j in range(r)) for D in range(full+1)]
reps = sorted(set(canon), key=lambda D: (D.bit_count(), D))
triples = [(rot(0b1011, j), 0) for j in range(r)] + [
           (rot(0b1101, j), 1) for j in range(r)]

def submasks(D):
    S = D
    while True:
        yield S
        if not S:
            break
        S = (S-1) & D

# For each nonempty row set R keep slack |R|-1 minus the number
# of chosen residual supports contained in R, in four bit planes.
slack = tuple(sum(1 << R for R in range(1, full+1)
                  if ((R.bit_count()-1) >> b) & 1) for b in range(4))

@cache
def supersets(e):
    return sum(1 << R for R in range(1, full+1) if e & ~R == 0)

def occupancy(D, S):
    edges = [(supersets(e & ~S), 1 << (8*kind), 16 << (8*kind))
             for e, kind in triples
             if e & ~D == 0 and (e & ~S).bit_count() >= 2]
    hist = Counter()
    def visit(i, code, b0, b1, b2, b3):
        hist[code] += 1
        positive = b0 | b1 | b2 | b3
        at_least_two = b1 | b2 | b3
        for j in range(i, len(edges)):
            m, single, double = edges[j]
            if m & ~positive:
                continue
            c = m & ~b0
            d = c & ~b1
            visit(j+1, code+single, b0^m, b1^c, b2^d, b3^(d & ~b2))
            if not (m & ~at_least_two):
                c = m & ~b1
                visit(j+1, code+double, b0, b1^m, b2^c, b3^(c & ~b2))
    visit(0, 0, *slack)
    return hist

# A restriction type (D,q) has all supports internal to D, its private
# singletons, and q additional coloops. Group only lower-flat counts.
tables = {}
for D in reps:
    stabilizer = [j for j in range(r) if rot(D, j) == D]
    orbits = Counter(min(rot(S, j) for j in stabilizer) for S in submasks(D))
    tab = Counter()
    for S, mult in orbits.items():
        for code, n in occupancy(D, S).items():
            tab[canon[S], code] += mult*n
    tables[D] = tuple((S, code, n) for (S, code), n in tab.items())

codes = {code for tab in tables.values() for _, code, _ in tab}
digits = {c: tuple((c >> (4*j)) & 15 for j in range(4)) for c in codes}
card = {c: a+2*b+d+2*e for c, (a,b,d,e) in digits.items()}
print("restriction tables ready:", len(reps), "row orbits;",
      len(codes), "occupancy signatures;", round(monotonic()-start, 2), "s", flush=True)

def gamma(H):
    residual = list(H)
    out = []
    for j in range(s//2+1):
        a = residual[j]
        out.append(a)
        for k in range(s-2*j+1):
            residual[j+k] -= a*comb(s-2*j, k)
    assert not any(residual)
    return tuple(out)

def evaluate(u, v):
    weights = {c: u**a * comb(u,2)**b * v**d * comb(v,2)**e
               for c,(a,b,d,e) in digits.items()}
    F = {}
    flat_counts = [0]*(r+1)
    for D in reps:
        d = D.bit_count()
        counts = defaultdict(int)
        for S, c, n in tables[D]:
            if weights[c]:
                counts[S, card[c]] += n*weights[c]
        for q in range(1 if D == full else r-d):
            rk = d+q
            if rk == 0:
                F[D,q] = (1,)
                continue
            sums = [[0]*(rk-h+1) for h in range(rk+1)]
            for (S, k), n in counts.items():
                for ell in range(q+1):
                    h = rk-S.bit_count()-k-ell
                    mult = n*comb(q,ell)
                    if D == full:
                        flat_counts[rk-h] += mult
                    if h == 0:
                        assert (S,k+ell,mult) == (D,q,1)
                        continue
                    assert h > 0
                    row = sums[h]
                    for i, a in enumerate(F[S,k+ell]):
                        row[i] += mult*a
            # F*=A^{-1}, A_FT=(-1)^h [h+1]_x. At the final top,
            # H*=F*Z(-x) cancels the last monomial of each [h+1]_x.
            top = D == full
            P = [0]*(rk+1-int(top))
            for h in range(1,rk+1):
                sign = 1 if h%2 else -1
                for i, a in enumerate(sums[h]):
                    for j in range(h+1-int(top)):
                        P[i+j] += sign*a
            assert P == P[::-1]
            if top:
                return gamma(P), tuple(P), tuple(flat_counts)
            F[D,q] = tuple(P)

nodes = [(u,n-u) for n in range(s+1) for u in range(n+1)]
values = {}
for u,v in nodes:
    values[u,v], H, ranks = evaluate(u,v)
    if (u,v) in {(0,0),(1,0),(1,1)}:
        print("sample", (u,v), "flat counts by rank", ranks, "H*", H,
              "G", values[u,v], flush=True)

C = {}
for a,b in nodes:
    C[a,b] = tuple(sum((-1)**(a-i+b-j)*comb(a,i)*comb(b,j)*values[i,j][k]
                       for i in range(a+1) for j in range(b+1))
                   for k in range(s//2+1))
assert all(C[a,b] == C[b,a] for a,b in nodes)
for u,v in [(3,6),(9,2),(17,11)]:
    direct = evaluate(u,v)[0]
    pred = tuple(sum(comb(u,a)*comb(v,b)*c[k] for (a,b),c in C.items())
                 for k in range(s//2+1))
    assert pred == direct
    print("off-simplex check", (u,v), direct)
print("binomial coefficients C[a,b], a>=b, ascending in t:")
for a,b in nodes:
    if a >= b:
        print((a,b), C[a,b])

z = sp.symbols("z")
B = sp.Poly(sum(c*(-z)**i for i,c in enumerate(C[0,0])),z)
intervals = B.intervals(eps=sp.Rational(1,2**60))
assert len(intervals) == s//2 and all(m == 1 and l > 0 for (l,h),m in intervals)

def signed_bounds(c, lo, hi, den, sign):
    low = high = 0
    for i, v in enumerate(c):
        k = sign*(-1)**i*v*den**(len(c)-1-i)
        p,q = k*lo**i, k*hi**i
        low += min(p,q)
        high += max(p,q)
    return low, high

for bits in (16,24,32,48):
    den = 1 << bits
    boxes = [(int(sp.floor(l*den)),int(sp.ceiling(h*den)))
             for (l,h),m in intervals]
    assert all(hi < lo for (_,hi),(lo,_) in zip(boxes,boxes[1:]))
    bounds = [[(ab,*signed_bounds(c,lo,hi,den,(-1)**j))
               for ab,c in C.items() if ab != (0,0) and any(c)]
              for j,(lo,hi) in enumerate(boxes)]
    if all(low > 0 or high < 0 for row in bounds for _,low,high in row):
        break
print("Boolean positive root magnitudes in boxes /", den, boxes)
bad = [(j+1,ab,lo,hi) for j,row in enumerate(bounds) for ab,lo,hi in row if lo <= 0]
print("signed lower-bound minima, scaled by denominator^4:",
      [min(lo for ab,lo,hi in row) for row in bounds])
print("non-Boolean nonzero coefficients:", sum(any(c) for ab,c in C.items() if ab != (0,0)),
      "nonpositive leading coefficients:", [ab for ab,c in C.items() if any(c) and c[-1] <= 0],
      "failed or unresolved Boolean-root signs:", bad, "seconds", round(monotonic()-start,2))
```
