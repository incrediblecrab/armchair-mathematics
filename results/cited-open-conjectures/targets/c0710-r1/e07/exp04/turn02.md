```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod

N, B = 57, 56
primes = (31,37,41,43,47,53,59,61,67,71,73,79)
families = list(combinations(primes, 8))

def cert(n, q, a):
    out = []
    for i in range(n):
        v = a+i*q
        if v >= 0 and (r := isqrt(v))**2 == v:
            out.append((i,r))
    return out

# A uniform ceiling for the same window scan, including windows without anchors.
sq48 = {r*r % 48 for r in range(48)}
for n in (57,70):
    ceiling, q48, a48 = max(
        (sum((a+i*q) % 48 in sq48 for i in range(n)), q, a)
        for q in range(48) if gcd(q,48) == 1 for a in range(48))
    print("N, mod-48 ceiling for gcd(q,6)=1, attaining (q,a) residues, benchmark:",
          n, ceiling, (q48,a48), len(cert(n,24,1)), flush=True)

@lru_cache(None)
def masks(m, qm):
    sq = {r*r % m for r in range(m)}
    return tuple(sum(1 << (j+B) for j in range(-B,B+1)
                     if (r*r+j*qm) % m in sq) for r in range(m))

def scan(ps, e):
    q = prod(ps)**e
    ds = [1]
    for p in ps:
        ds = [d*p**k for d in ds for k in range(e+1)]
    m1,m2,m3,m4 = (masks(m,q%m) for m in (64,63,65,11))
    best = [0,0]   # all anchors; primitive anchors only
    witness = [None,None]
    anchors = windows = 0

    # q is odd: h=2 is impossible. At h=4 both factors must be even,
    # and dividing both by two leaves an ordered factor pair of q.
    for h in (1,3,4):
        v = h*q
        divs = ds if h == 1 else ([*ds, *(3*d for d in ds)] if h == 3
                                  else (2*d for d in ds))
        eligible = ((1 << (2*B+1)) - (1 << h)) ^ (1 << B) ^ (1 << (B+h))
        for d in divs:
            if d*d > v:
                continue
            s = v//d
            assert d*s == v and (s-d)%2 == 0
            x = (s-d)//2
            anchors += 1
            windows += N-h
            bits = eligible & m1[x%64] & m2[x%63] & m3[x%65] & m4[x%11]
            if bits.bit_count()+2 <= best[1]:
                continue
            xsq = x*x
            hits = [0,h]
            while bits:
                bit = bits & -bits
                bits ^= bit
                j = bit.bit_length()-1-B
                z = xsq+j*q
                if z >= 0 and isqrt(z)**2 == z:
                    hits.append(j)
            if len(hits) <= best[1]:
                continue
            primitive = gcd(x,q) == 1
            if not primitive and len(hits) <= best[0]:
                continue
            hits.sort()
            left = 0
            for right,j in enumerate(hits):
                if j < h:
                    continue
                start = j-B
                while hits[left] < start:
                    left += 1
                c = right-left+1
                for t in range(1+int(primitive)):
                    if c > best[t]:
                        best[t] = c
                        witness[t] = xsq+start*q
    for t in (0,1):
        assert len(cert(N,q,witness[t])) == best[t]
    return q, best, witness, anchors, windows

# No single eight-prime P is specified; cover all choices from the supplied
# 57-term prime interval, for both requested exponents.
for e in (1,2):
    hist = Counter()
    na = nw = 0
    strongest = [None,None]
    for ps in families:
        q, best, a, anchors, windows = scan(ps,e)
        hist[tuple(best)] += 1
        na += anchors
        nw += windows
        for t in (0,1):
            if strongest[t] is None or best[t] > strongest[t][0]:
                strongest[t] = (best[t],ps,q,a[t],cert(N,q,a[t]))
        if best[0] > len(cert(N,24,1)):
            print("WIN", N,q,a[0],cert(N,q,a[0]),flush=True)
    print("e, steps, anchors, anchor-window incidences, histogram (all,primitive):",
          e,len(families),na,nw,sorted(hist.items()),flush=True)
    print("strongest all and primitive witnesses:",strongest,flush=True)

thresholds = Counter()
for ps in families:
    lo,hi = prod(ps[:4]),prod(ps[4:])
    e = 1
    while hi**e <= B*lo**e:
        e += 1
    thresholds[e] += 1
print("first exponent with D^2 > 56q, number of eight-prime bases:",
      sorted(thresholds.items()))
```
