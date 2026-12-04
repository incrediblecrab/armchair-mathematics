```python
from fractions import Fraction
from math import gcd
from time import monotonic
import numpy as np
from sympy import integer_nthroot

# Reyssat has a square denominator. Close the entire square-denominator
# subfamily out to q=2^24, including growing d and with no cap on k.
K, Q, T = 2**23, 2**24, 3
start = monotonic()

def root(n, s):
    return int(integer_nthroot(n, s)[0])

def dlimit(q):
    return root((T**5*q**20 - 1)//K**8, 15)

# Turn 4 covers k<=K. For k>K, R>=1/3 requires d<=dlimit(q).
# Also d^3 p^8 < 6q^12. With q=t^2 and d>=2 this gives p<t^3:
# just three base-t digits determine the only possible p.
# For d=1 the unique residue mod q^5 is 1, and p>=q^5 is too large.
D = dlimit(Q)
scale = np.ones(D + 4097, dtype=np.int64)
for j in range(2, root((D+4096)**3, 8)+1):
    a = root(j**8-1, 3) + 1
    b = root((j+1)**8-1, 3) + 1
    scale[a:b] = j
assert 24**5 < K and 4**8 > 6*3**8

def tables(t):
    xs = [x for x in range(1, t) if gcd(x, t) == 1]
    if t % 5 == 0 or len(xs) % 5 == 0:
        return None
    y, base, slope, curve, inv = np.zeros((5,t), dtype=np.int64)
    for x in xs:
        r = pow(x, 5, t)
        assert not inv[r]
        y[r] = x
        base[r] = (x**5//t) % (t*t)
        slope[r] = 5*x**4 % (t*t)
        curve[r] = 10*x**3 % t
        inv[r] = pow(5*x**4, -1, t)
    return y, base, slope, curve, inv

def lift(t, tab, rows):
    # d=t*row+r. Expand (y+t*h+t^2*j)^5 modulo t^3.
    y, base, slope, curve, inv = tab
    delta = rows[:,None] - base
    h = (delta*inv) % t
    j = (((delta - slope*h)//t - curve*h*h)*inv) % t
    return y + t*(h+t*j)

assert int(lift(3, tables(3), np.array([0]))[0,2]) == 23
print("Q,K,max d:", Q,K,D, flush=True)
for tl, th in [(513,1023),(1025,2047),(2049,3071),(3073,4095)]:
    nt = units = short = congruent = retained = hits = 0
    best = None
    for t in range(tl, th+1, 2):
        tab = tables(t)
        if tab is None:
            continue
        nt += 1
        q, m = t*t, t**10
        lim = dlimit(q)
        unit = tab[-1] != 0
        full, tail = divmod(lim+1, t)
        units += full*int(unit.sum()) + int(unit[:tail].sum()) - 1  # omit d=1
        stop = lim//t + 1
        chunk = max(1, 65536//t)
        for i in range(0, stop, chunk):
            end = min(stop, i+chunk)
            rows = np.arange(i, end, dtype=np.int64)
            pmat = lift(t, tab, rows)
            # All arrays are int64. The largest filter product is bounded
            # by 3*4096^3*floor((D+4096)^(3/8)), well below 2^63.
            sc = scale[i*t:end*t].reshape(-1,t)
            mask = unit & (pmat > 24*q) & (3*pmat*sc < 4*t**3)
            ii, rr = np.nonzero(mask)
            pp = pmat[ii,rr].tolist()
            dd = ((i+ii)*t+rr).tolist()
            for p,d in zip(pp,dd):
                if not 2 <= d <= lim or gcd(p,d) != 1:
                    continue
                short += 1
                U = p**5-d
                k, rem = divmod(U,m)
                if rem or k <= K or integer_nthroot(k,5)[1]:
                    continue
                congruent += 1
                P = d*p*k*q
                R = Fraction(U**2,P**3)
                assert R == Fraction(q**12,(d*p)**3*U)
                assert gcd(p,k*q) == 1
                row = (R,q,d,p,k)
                if best is None or row > best:
                    best = row
                if T*R >= 1:
                    retained += 1
                    assert (2*p*q-1)**5 < k*(2*q*q)**5
                    hits += R > 1
                    print("retained (R,q,d,p,k),M,P,M^2,P^3:",
                          row,U,P,U**2,P**3, flush=True)
        for d in (2, lim-1, lim):
            if gcd(d,t) == 1:
                z = int(lift(t,tab,np.array([d//t]))[0,d%t])
                assert 0 < z < t**3 and pow(z,5,t**3) == d % t**3
    print("t range:", (tl,th),
          "[admissible squares, unit defects d>=2, short coprime roots,"
          " eligible lifts, R>=1/3, hits]:",
          [nt,units,short,congruent,retained,hits],
          "best lift:", best, "elapsed:",round(monotonic()-start,1), flush=True)
```
