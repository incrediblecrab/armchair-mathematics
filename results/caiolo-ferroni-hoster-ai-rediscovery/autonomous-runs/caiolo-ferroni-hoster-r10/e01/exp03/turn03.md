```python
from itertools import accumulate
from math import comb, factorial
from time import monotonic

# Increasing integer coordinates for positive dyadics y, used to evaluate G(-y).
S = 1 << 20
def dyad(u):
    e, m = divmod(u, S)
    p = S + m
    z = (p & -p).bit_length() - 1
    e += z - 20
    return (p >> z) << max(e, 0), max(-e, 0)

def sign(g, u):
    p, s = dyad(u)
    h, shift = g[-1], 0
    for a in reversed(g[:-1]):
        shift += s
        h = (a << shift) - p*h
    return (h > 0) - (h < 0)

def witnesses(g, prev, pts):
    d = len(g)-1
    exps = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    low, high = (min(exps)-2)*S, (max(exps)+2)*S
    if pts:
        low, high = min(low,pts[0]), max(high,pts[-1])
    out = [low]
    for j in range(1,d):
        lo, hi = pts[j-1:j+1]
        want = (-1)**j
        while hi-lo > 1:
            mid = (lo+hi)//2
            if sign(g,mid) == want:
                out.append(mid)
                break
            v = sign(prev,mid)
            if v == 0:
                return None
            if v == want:
                hi = mid
            else:
                lo = mid
        else:
            return None
    out.append(high)
    assert len(out) == d+1 and all(a<b for a,b in zip(out,out[1:]))
    assert all(sign(g,u) == (-1)**i for i,u in enumerate(out))
    return out

start = monotonic()
A, c, rows = [None,[1]], [0,1], []
prev, pts = None, None
last = 0
for n in range(2, 401):
    D, d = n-2, (n-2)//2
    c = [0]+[c[k-1]+(n-1)*c[k] for k in range(1,n)]+[1]
    delta, H = [0]*n, [0]*(D+1)
    for k in range(1,n):
        gap, ck = n-k, c[k]
        for j,a in enumerate(A[k]):
            w = ck*a
            H[j] += w
            if gap >= 2:
                delta[j+1] += w
                delta[j+gap] -= w
    A.append(list(accumulate(delta))[:-1])
    H = [a+b for a,b in zip(H,A[n])]
    assert H == H[::-1] and H[0] == factorial(n-1)
    rows.append([comb(D,i) for i in range(d+1)])
    g = H[:d+1]
    for j in range(d):
        row, a = rows[D-2*j], g[j]
        for i in range(1,d-j+1):
            g[j+i] -= a*row[i]
    assert all(a>0 for a in g)
    if n == 8:
        assert g == [5040,147518,416724,85680]
    if not d:
        continue
    newpts = witnesses(g,prev,pts)
    if newpts is None:
        print("Witness search inconclusive, not a deficit: n =",n,flush=True)
        break
    last, prev, pts = n, g, newpts
    if n == 9:
        print("K9 gamma:",g,"interior dyadics (p,s) for -p/2^s:",
              [dyad(u) for u in pts[1:-1]],flush=True)
    if n % 25 == 0:
        print("Certified through",n,"gamma degree",d,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 230:
        break
print("Last consecutive certificate:",last,"distinct negative gamma roots:",len(prev)-1)
```
