```python
from math import gcd, isqrt, prod
from fractions import Fraction
from collections import Counter
from time import monotonic
import numpy as np
from sympy import divisors, factorint, integer_nthroot, primerange

# Construct a height-complete subtable: every quality > 3/2 triple up to C
# with either b or c a perfect power of any exponent >= 4. No bound on N.
C = 10**12
start = monotonic()
def iroot(x, n):
    return int(integer_nthroot(x, n)[0])

powers = {}
for s in range(4, C.bit_length()):
    for p in range(2, iroot(C, s) + 1):
        powers[p**s] = prod(map(int, factorint(p)))

# For fixed T=b or c, write x,y for the other terms, rad(x)<=rad(y).
# Then rad(x)^2 rad(T) <= N and N^3 < c^2 <= min(C,2T-1)^2.
caps = {T: iroot(min(C, 2*T-1)**2 - 1, 3) for T in powers}
rmax = max(isqrt(caps[T] // rt) for T, rt in powers.items())
xs, rs = [], []
for r in range(1, rmax+1):
    F = factorint(r)
    if any(e != 1 for e in F.values()):
        continue
    vals = [1]
    for l in F:
        nxt = []
        for v in vals:
            v *= int(l)
            while v <= C:
                nxt.append(v)
                v *= int(l)
        vals = nxt
    xs.extend(vals)
    rs.extend([r]*len(vals))
xs, rs = np.array(xs, dtype=np.int64), np.array(rs, dtype=np.int64)
primes = list(map(int, primerange(2, iroot(C, 3)+1)))

def radicals(ys):
    out = ys.copy()
    rem = ys.copy()
    ix = np.arange(len(ys))

    def finish(v, idx):
        # At most two prime factors with multiplicity remain. Only a
        # prime square can still require a correction to the radical.
        h = np.sqrt(v).astype(np.int64)
        assert np.all(h*h <= v) and np.all(v < (h+1)*(h+1))
        sq = (h*h == v)
        out[idx[sq]] //= h[sq]

    for j, l in enumerate(primes):
        if j % 8 == 0:
            end = rem < l**3
            finish(rem[end], ix[end])
            rem, ix = rem[~end], ix[~end]
            if not len(rem):
                break
        sel = np.flatnonzero(rem % l == 0)
        if not len(sel):
            continue
        v = rem[sel] // l
        repeats = np.flatnonzero(v % l == 0)
        while len(repeats):
            out[ix[sel[repeats]]] //= l
            v[repeats] //= l
            repeats = repeats[v[repeats] % l == 0]
        rem[sel] = v
    finish(rem, ix)
    return out

rows, batches = {}, []
pending = total = 0
def flush():
    global pending, total
    if not pending:
        return
    T, rt, x, rx, y, cap = (np.concatenate(v) for v in zip(*batches))
    ry = radicals(y)
    for i in np.flatnonzero((rx <= ry) & (ry <= cap // (rt*rx))):
        a,b,c = sorted(map(int, (T[i],x[i],y[i])))
        N = int(rt[i])*int(rx[i])*int(ry[i])
        if c*c <= N**3:
            continue
        assert a < b and a+b == c and gcd(a,b) == 1 and int(T[i]) in (b,c)
        if (a,b,c) not in rows:
            F = tuple(factorint(n) for n in (a,b,c))
            assert prod(prod(f) for f in F) == N
            rows[a,b,c] = N,F
    total += pending
    pending = 0
    batches.clear()

for T, rt in sorted(powers.items()):
    cap = caps[T]
    stop = int(np.searchsorted(rs, isqrt(cap//rt), side="right"))
    x, rx = xs[:stop], rs[:stop]
    ok = (x < 2*T) & (x != T) & (np.gcd(rx, rt) == 1)
    x, rx = x[ok], rx[ok]
    plus = (x < T) & (x <= C-T)
    for xx, rr, yy in [(x,rx,np.abs(T-x)), (x[plus],rx[plus],T+x[plus])]:
        if not len(xx):
            continue
        batches.append((np.full_like(xx,T), np.full_like(xx,rt), xx, rr, yy,
                        np.full_like(xx,cap)))
        pending += len(xx)
    if pending >= 100000:
        flush()
flush()

stats, eligible, hits = Counter(), [], []
for (a,b,c),(N,(Fa,Fb,Fc)) in sorted(rows.items()):
    stats["quality>3/2"] += 1
    if b*b <= N**3:
        continue
    stats["b-filter"] += 1
    for T,Ft,U,Fu in [(b,Fb,c,Fc),(c,Fc,b,Fb)]:
        for s in map(int, divisors(gcd(*Ft.values()))):
            if s < 4:
                continue
            stats["power orientations/degrees"] += 1
            p = prod(int(l)**(e//s) for l,e in Ft.items())
            q = prod(int(l)**(e//s) for l,e in Fu.items())
            k = U // q**s
            assert p**s == T and U == k*q**s
            if q == 1 or k == 1:
                stats["q=1" if q == 1 else "k=1"] += 1
                continue
            P = a*p*k*q
            assert gcd(p,q*k) == 1 and P % N == 0
            rec = (Fraction(b*b,P**3),(a,b,c),(s,p,q,k),N,P)
            eligible.append(rec)
            if b*b > P**3:
                L,K,H = (2*p*q-1)**s, k*(2*q*q)**s, (2*p*q+1)**s
                assert L < K < H
                hits.append((rec,b*b-P**3,L,K,H))

assert (Fraction(4782969,10609624),(2,6436341,6436343),(5,23,9,109),15042,45126) in eligible
print("height, distinct powers, support cap, candidate relations, elapsed seconds:",
      C,len(powers),rmax,total,round(monotonic()-start,2))
print("stats:",dict(stats),"eligible:",len(eligible),"hits:",hits)
print("complete quality subtable (a,b,c,N):", [(a,b,c,rows[a,b,c][0]) for a,b,c in sorted(rows)])
print("eligible by decreasing b²/P³:",sorted(eligible,reverse=True))
```
