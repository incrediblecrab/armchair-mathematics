```python
from collections import defaultdict
from fractions import Fraction
from itertools import accumulate
from math import comb, prod

R = 40
S = [[0] * (R+1) for _ in range(R+1)]
S[0][0] = 1
for n in range(1, R+1):
    for p in range(1, n+1):
        S[n][p] = S[n-1][p-1] + p*S[n-1][p]

def gamma(H):
    n = len(H)-1
    assert H == H[::-1]
    h = H[:]
    g = []
    for i in range(n//2+1):
        g.append(h[i])
        for j in range(n-2*i+1):
            h[i+j] -= g[-1]*comb(n-2*i, j)
    assert not any(h)
    return tuple(g)

def endpoints(m):
    # K=(F*)^{-1}; K H* = zeta^{rev,sgn} by 4.6-4.7.
    # An upper interval on p surviving blocks is full if z>0;
    # if z=0 its missing coordinate hyperplanes are unmarked singleton blocks.
    powers = [m**j for j in range(R+1)]
    W = [1] + [0]*R
    B = [None]      # H of the full arrangement
    E = [None]      # (H_full - H_empty)/r
    out = {}
    for r in range(1, R+1):
        W = [(1+p*m)*W[p] + (W[p-1] if p else 0) for p in range(R+1)]
        sign = (-1)**(r+1)
        b = [sign] + [0]*(r-1) + [-sign]
        e = [0]*(r+1)
        for p in range(1, r):
            h = r-p
            a = (-1)**(h+1)
            w = a*W[p]
            v = a*S[r-1][p]*powers[h-1]      # excluded z=1 flats, per coordinate
            u = a*S[r-1][p-1]*powers[h]      # distinguished singleton, z=0
            for i, (Bpi, Epi) in enumerate(zip(B[p], E[p])):
                cb, ce = w*Bpi, v*Bpi + u*Epi
                b[i] += cb
                b[i+h+1] -= cb
                e[i] += ce
                e[i+h+1] -= ce
        assert sum(b) == sum(e) == 0
        B.append(list(accumulate(b[:-1])))
        E.append(list(accumulate(e[:-1])))
        if r >= 2:
            empty = [x-r*y for x,y in zip(B[r], E[r])]
            pair = gamma(empty), gamma(B[r])
            common = prod(1+i*m for i in range(r-1))
            assert (pair[0][0], pair[1][0]) == (
                common*(r-1)*(m-1), common*(1+(r-1)*m))
            out[r] = pair
    return out

values = {m: endpoints(m) for m in [*range(2, R+3), 128]}
assert values[2][7] == ((62370,1505700,3719100,685440),
                        (135135,3200568,7678944,1370880))

def newton(r, k):
    data = [values[m][r][k] for m in range(2, r+2)]
    rows = []
    while data:
        rows.append(data[0])
        data = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(data,data[1:])]
    for m in (r+2, 128):
        assert tuple(sum(comb(m-2,j)*u for j,u in enumerate(col))
                     for col in zip(*rows)) == values[m][r][k]
    return rows

def simple_key(t):
    return max(t.numerator, t.denominator), t.numerator+t.denominator

def certificate(rows, r):
    d = len(rows[0])-1
    if any(v[0] <= 0 or v[-1] <= 0 for v in rows):
        return None
    if d <= 1:
        return []
    grid = sorted({Fraction(16+i,16)*Fraction(2)**e
                   for e in range(-r-3, 2*r.bit_length()+3) for i in range(16)}
                  | {Fraction(i,j) for i in range(1,13) for j in range(1,81)})
    runs = []
    for t in grid:
        a, b = -t.numerator, t.denominator
        weights = [a**i*b**(d-i) for i in range(d+1)]
        v0 = sum(x*y for x,y in zip(weights,rows[0]))
        s = (v0>0)-(v0<0)
        if not s or any(s*sum(x*y for x,y in zip(weights,row)) <= 0
                        for row in rows[1:]):
            continue
        if not runs or runs[-1][0] != s:
            runs.append([s,t])
        elif simple_key(t) < simple_key(runs[-1][1]):
            runs[-1][1] = t
    cuts = []
    for s,t in runs:
        if s == (-1)**(len(cuts)+1) and len(cuts) < d-1:
            cuts.append(t)
    return cuts if len(cuts) == d-1 else None

passed, missed = [], []
for r in range(2,R+1):
    rows = newton(r,0) + newton(r,1)
    cuts = certificate(rows,r)
    if cuts is None:
        missed.append(r)
    else:
        passed.append(r)
        if r in (7,9,11,16,24,32,40):
            print("rank",r,"cuts outward:", " ".join(str(-t) for t in cuts),
                  flush=True)
print("All-integer-m Newton certificates:",passed)
print("No simultaneous certificate from grid:",missed)
```
