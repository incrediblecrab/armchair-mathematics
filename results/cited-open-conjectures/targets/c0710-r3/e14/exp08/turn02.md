```python
from math import gcd, isqrt, prod, comb
from collections import Counter
from sympy import factorint

N = 222
odd = (3, 5, 7, 11, 13, 17, 19, 23)
dfac = [None] + [dict(factorint(d)) for d in range(1, N)]

def hits(q, a):
    return [i for i in range(N)
            if (t := a+i*q) >= 0 and isqrt(t)**2 == t]

def exponent(p, k):
    j, h = 0, 1
    while h < 2**k:
        j, h = j+1, h*p
    return j

def search(label, blocks):
    D = prod(p**j for p, j in blocks.items())
    q = 8*D
    H = isqrt((N-1)*q//256)  # delta3=2U, so the short-offset condition is U<=H
    base = {2: 1, **blocks}    # factorization of q/4
    sieves = []
    for p in (29,31,37,41,43,47,53,59,61,67,71,73):
        qr = {j*j % p for j in range(p)}
        qi = q % p
        sieves.append((p, [sum(1 << e for e in range(1,N-1)
                              if (r*r+e*qi) % p in qr)
                           for r in range(p)]))

    pairs = shortpairs = exact_tests = quads = placements = 0
    starts = set()
    bestn, best = 0, None
    firstquad = None
    endpoint_hist = Counter()
    for d in range(1,N):
        # Enumerate the last offset first. 2U=delta3, UW=dq/4,
        # x=W-U. This enumerates the integral primitive part of all
        # CRT lattices simultaneously, without any root-height cutoff.
        M = d*q//4
        cap = isqrt(M-1)
        fac = base.copy()
        for p,j in dfac[d].items():
            fac[p] = fac.get(p,0)+j
        us = [1]
        for p,j in fac.items():
            choices = (p**j,) if p in base else tuple(p**h for h in range(1,j+1))
            us += [v*t for t in choices for v in us if v*t <= cap]
        for U in us:
            W = M//U
            x, z = W-U, W+U
            xx = x*x
            assert x > 0 and gcd(x,q) == 1 and z*z-xx == d*q
            pairs += 1
            shortpairs += U <= H
            mask = (1 << d)-2
            for p,table in sieves:
                mask &= table[x % p]
                if not mask:
                    break
            mid = []
            while mask:
                bit = mask & -mask
                mask -= bit
                e = bit.bit_length()-1
                t = xx+e*q
                y = isqrt(t)
                exact_tests += 1
                if y*y == t:
                    assert x < y < z and (y*y-xx) % q == 0
                    mid.append((e,y))
            n = len(mid)+2
            endpoint_hist[n] += 1
            if n > bestn:
                bestn, best = n, (xx,[0]+[e for e,y in mid]+[d])
            if U <= H and len(mid) >= 2:
                count = comb(len(mid),2)
                quads += count
                placements += count*(N-d)
                starts.update(xx-j*q for j in range(N-d))
                if firstquad is None:
                    firstquad = (x,mid[0],mid[1],(d,z))
                    inv = pow(x,-1,D)
                    for e,y in (*mid[:2], (d,z)):
                        c = y*inv % D
                        assert c*c % D == 1 and (y-x-x*(c-1)) % D == 0

    # Every window having >=2 hits has a first and last hit, so the
    # unrestricted endpoint histogram also certifies the exact maximum.
    assert best is not None and hits(q,best[0]) == best[1]
    placement_hist = Counter(len(hits(q,a)) for a in starts)
    print("label, prime powers, q, H:", label, [p**j for p,j in blocks.items()], q, H)
    print("all pairs, short pairs, exact middle tests, all endpoint hit histogram:",
          pairs, shortpairs, exact_tests, sorted(endpoint_hist.items()))
    print("short quads, placements with multiplicity, distinct placements, placement histogram:",
          quads, placements, len(starts), sorted(placement_hist.items()))
    print("first short quad, primitive maximum, witness (a,indices):",
          firstquad, bestn, best, flush=True)
    return bestn

print("benchmark indices:", hits(24,1), flush=True)
assert search("control", {3:1}) == len(hits(24,1))
for k in range(10,17):
    search(k, {p:exponent(p,k) for p in odd})
```
