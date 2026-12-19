```python
from math import gcd, isqrt, prod
from bisect import bisect_left, bisect_right
from collections import Counter
from sympy import divisors, primerange

M = 8 * prod(primerange(3, 32))
C = 2 * 23 * 29 * 31
P_list = [p for p in primerange(32, (M - 1) // C**2 + 1)]
assert P_list[0] == 37 and P_list[-1] == 467 and 37**2 * C**2 > M
large_primes = list(primerange(101, 150))[:8]
extra_q = 120 * prod(large_primes)
benchmark = [i for i in range(57) if isqrt(1 + 24*i)**2 == 1 + 24*i]
print("M, cutoff numerator/denominator, number of primes:", M, (M, C**2), len(P_list))
print("benchmark:", benchmark, "separate step factors:", large_primes, flush=True)

def scan(q):
    # Bit n+56 represents offset n. These sieves only reject nonsquares.
    tables = []
    for p in (37, 41, 43, 47, 53, 59, 61, 67, 71, 73):
        if q % p == 0:
            continue
        residues = {j*j % p for j in range(p)}
        tab = [sum(1 << (n+56) for n in range(-56, 57)
                   if (r*r + n*(q % p)) % p in residues) for r in range(p)]
        tables.append((p, tab))

    hist = Counter()
    pairs = 0
    best, witness = 0, None
    for h in range(1, 5):
        # Even U,V are necessary: write U=2u,V=2v, so uv=hq/4.
        k = h*q//4
        assert 4*k == h*q
        forced = (1 << 56) | (1 << (56+h))
        other = ((1 << 113) - (1 << h)) ^ forced
        for u in divisors(k):
            if u*u > k:
                break
            v = k//u
            x = v-u
            pairs += 1
            mask = other
            for p, tab in tables:
                mask &= tab[x % p]
                if not mask:
                    break
            s = x*x
            hits = [0, h]
            while mask:
                bit = mask & -mask
                mask ^= bit
                n = bit.bit_length() - 57
                t = s + n*q
                if t >= 0 and isqrt(t)**2 == t:
                    hits.append(n)
            hits.sort()
            if len(hits) == 2:
                hist[2] += 57-h
                starts = (0,) if best < 2 else ()
            else:
                starts = range(h-56, 1)
            for start in starts:
                count = bisect_right(hits, start+56) - bisect_left(hits, start)
                if len(hits) != 2:
                    hist[count] += 1
                if count > best:
                    a = s + start*q
                    indices = [i for i in range(57) if a+i*q >= 0
                               and isqrt(a+i*q)**2 == a+i*q]
                    assert indices == [n-start for n in hits if start <= n <= start+56]
                    best, witness = count, (a, q, indices)
    return pairs, hist, best, witness

def group(label, params):
    pairs, windows, peaks = 0, Counter(), Counter()
    best, witness = 0, None
    for param, q in params:
        num, hist, peak, obj = scan(q)
        pairs += num
        windows.update(hist)
        peaks[peak] += 1
        if peak > best:
            best, witness = peak, (param, obj)
        if peak >= 13:
            print("COUNTEREXAMPLE:", param, obj, flush=True)
    print(label, "pairs:", pairs, "labelled windows:", sum(windows.values()),
          "window histogram:", sorted(windows.items()), "per-step peaks:", sorted(peaks.items()),
          "best witness (parameter,(a,q,indices)):", witness, flush=True)

group("remaining MP", [(p, M*p) for p in P_list])
group("core alone (endpoint after removing a common square factor)", [(1, M)])
group("separate proposal", [(tuple(large_primes), extra_q)])
```
