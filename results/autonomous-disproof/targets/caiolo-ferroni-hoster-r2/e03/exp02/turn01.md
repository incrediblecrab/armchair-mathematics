```python
from itertools import product
from math import comb
from collections import Counter
import sympy as sp

x = sp.Symbol("x")

def flat_structure(p):
    caps = tuple(p[i] + p[(i+1) % 4] for i in range(4))
    R = sum(p)
    # A saturated coordinate stands for the entire type, even after enlargement:
    # no matching can use more than caps[i] elements of that type.
    def rank(b):
        B = sum(b)
        return min(B, R,
                   *(B-b[i]+caps[i] for i in range(4)),
                   *(B-b[i]-b[(i+1)%4]+R-p[(i+3)%4] for i in range(4)))

    ranks = {b: rank(b) for b in product(*(range(v+1) for v in caps))}
    flats = {}
    for b, k in ranks.items():
        if all(ranks[b[:i]+(b[i]+1,)+b[i+1:]] > k
               for i in range(4) if b[i] < caps[i]):
            flats[b] = k
    order = sorted(flats, key=flats.get)
    assert order[0] == (0,0,0,0) and order[-1] == caps and flats[caps] == R
    index = {b: j for j, b in enumerate(order)}
    lower = []
    for b in order:
        lower.append([(index[c], flats[c], *c)
                      for c in product(*(range(v+1) for v in b))
                      if c != b and c in flats])
    return caps, order, [flats[b] for b in order], lower

def chow(n, caps, order, ranks, lower):
    weights = []
    for cap, size in zip(caps, n):
        actual = list(range(cap)) + [size]
        weights.append([[comb(actual[b], actual[c]) for c in range(b+1)]
                        for b in range(cap+1)])
    F = [[1]]
    for j in range(1, len(order)):
        b = order[j]
        k = ranks[j]
        w0,w1,w2,w3 = [weights[i][b[i]] for i in range(4)]
        sums = [[0]*(t+1) for t in range(k)]
        for idx,t,a0,a1,a2,a3 in lower[j]:
            m = w0[a0]*w1[a1]*w2[a2]*w3[a3]
            row = sums[t]
            for h, z in enumerate(F[idx]):
                row[h] += m*z
        top = (j == len(order)-1)
        out = [0]*(k+1-int(top))
        for t, row in enumerate(sums):
            e = k-t
            sign = 1 if e % 2 else -1
            # Propositions 4.6-4.7: [e+1]_x for F, [e]_x for H at the top.
            for h, z in enumerate(row):
                for a in range(e+1-int(top)):
                    out[h+a] += sign*z
        F.append(out)
    return tuple(F[-1])

def gamma(H):
    D = len(H)-1
    rest = list(H)
    g = []
    for j in range(D//2+1):
        a = rest[j]
        g.append(a)
        for k in range(D-2*j+1):
            rest[j+k] -= a*comb(D-2*j,k)
    assert not any(rest)
    return tuple(g)

def polynomial(coeff):
    return sp.Poly.from_list(list(reversed(coeff)), x, domain=sp.QQ)

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(P):
    S = [P.sqf_part()]
    if S[0].degree() > 0:
        S.append(S[0].diff())
        while True:
            rem = -S[-2].rem(S[-1])
            if rem.is_zero:
                break
            S.append(rem.primitive()[1])
    v = (variations([s.LC()*(-1)**s.degree() for s in S]),
         variations([s.eval(0) for s in S]),
         variations([s.LC() for s in S]))
    return P.degree(), S[0].degree(), v

def separator(lo, hi):
    for den in range(1,10001):
        num = sp.ceiling(hi*den)-1
        if num > lo*den:
            return sp.Rational(num,den)
    return (lo+hi)/2

for p in [(1,2,3,3), (1,3,2,5)]:
    caps, order, ranks, lower = flat_structure(p)
    print("slots", p, "base", caps, "flat orbits by rank",
          tuple(ranks.count(k) for k in range(sum(p)+1)), flush=True)
    stats = Counter()
    polys, isolations = [], []
    for add in product((0,3,31), repeat=4):
        if sum(a != 0 for a in add) > 2:
            continue
        n = tuple(c+a for c,a in zip(caps,add))
        H = chow(n,caps,order,ranks,lower)
        g = gamma(H)
        P, Q = polynomial(g), polynomial(H)
        gs, hs = sturm(P), sturm(Q)
        stats[(gs,hs)] += 1
        polys.append(P)
        if add in [(0,0,0,0),(31,31,0,0),(31,0,31,0)]:
            print("n", n, "gamma ascending", g, flush=True)
        if hs[2][0]-hs[2][2] < hs[1] or hs[2][1]-hs[2][2] > 0:
            print("CANDIDATE", p, n, "H ascending", H, "gamma", g,
                  "Sturm (degree, sqfree degree, V(-inf,0,+inf))", hs, flush=True)
        if gs[0] == gs[1] == gs[2][0]-gs[2][1] and P.eval(0) != 0:
            isolations.append([ab for ab,m in P.intervals(eps=sp.Rational(1,10**8))])
    print("cases", len(polys), "distinct gamma", len(set(polys)),
          "joint Sturm statistics (gamma,H)", dict(stats), flush=True)
    d = (sum(p)-1)//2
    if len(isolations) == len(polys) and all(len(row)==d for row in isolations):
        cuts = []
        for j in range(d-1):
            left = max(row[j][1] for row in isolations)
            right = min(row[j+1][0] for row in isolations)
            if left < right:
                cuts.append(separator(left,right))
            else:
                print("no certified common gap after root", j+1, left, right)
        if len(cuts) == d-1:
            margins = [min(P.LC() for P in polys)]
            for j,u in enumerate(cuts,1):
                margins.append(min((-1)**(d-j)*sp.denom(u)**d*P.eval(u) for P in polys))
            margins.append(min(P.eval(0) for P in polys))
            assert all(m > 0 for m in margins)
            print("common interior separators", cuts,
                  "oriented integer minima (leading, cuts, constant)", margins, flush=True)
```
