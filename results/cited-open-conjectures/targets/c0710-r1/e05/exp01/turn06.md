```python
from collections import Counter, defaultdict
from math import gcd, isqrt, prod
from sympy import primerange

Q = 10**9
primes = list(primerange(3, 100))
powers = []
for p in primes:
    row, z = [], p
    while z < 100:
        row.append(z)
        z *= p
    powers.append(row)

def survivors(start=0, odd=1, factors=()):
    if factors:
        fs = sorted(factors, reverse=True)
        s, t = len(fs), 1
        while odd*t <= Q:
            q = odd*t
            r = 1 if t <= 2 else 2 if t == 4 else 4
            if (q > 640 and (r << s) >= 32 and q//fs[0] > 100000
                and 512*fs[0]**24 < 7**28*q**3
                and (s < 2 or (fs[0]*fs[1])**4 < 5488*q)
                and (s < 3 or prod(fs[:3])**2 < 56*q)):
                d, c = t, r
                for j in range(s+1):
                    if c > 8:
                        break
                    if ((c <= 2 and 512*d**24 >= 7**28*q**3)
                        or (c <= 4 and d**4 >= 5488*q) or d*d >= 56*q):
                        break
                    if j == s or 2*c > 8:
                        yield q, t, r, fs
                        break
                    d *= fs[j]
                    c *= 2
            t *= 2
    for i in range(start, len(primes)):
        if odd*primes[i] > Q:
            break
        for z in powers[i]:
            if odd*z > Q:
                break
            yield from survivors(i+1, odd*z, factors+(z,))

def projection(t, r, fs):
    # For 2^e >= 8, roots in one unit square class are +/-x mod 2^(e-1).
    options = [(1, 1), (t, r)]
    if t >= 2:
        options.append((2, 1))
    if t >= 8:
        options.append((t//2, 2))
    choices = []
    for d, c in options:
        for j in range(len(fs)+1):
            if c > 8:
                break
            choices.append((d, -c))
            if j < len(fs):
                d *= fs[j]
                c *= 2
    d, negc = max(choices)
    return d, -negc

stats, peak_hist = Counter(), Counter()
wins = []
for q, t, r, fs in survivors():
    stats["steps"] += 1
    d, c = projection(t, r, fs)
    h, rem = divmod(13, c)
    need = c*h*(h-1)//2 + rem*h
    assert q % d == 0 and need >= 5
    B = q//d
    pairs = defaultdict(list)
    # Every same-residue pair x<y has y=x+d*v and y^2-x^2=j*q.
    # Enumerate both endpoints exactly, without any root-height cutoff.
    for v in range(1, isqrt(56*q-1)//d+1):
        j0 = d*v*v//B + 1
        step = v//gcd(B,v)
        for j in range(((j0+step-1)//step)*step, 57, step):
            x, rem = divmod(j*B-d*v*v, 2*v)
            if rem or gcd(x,q) != 1:
                continue
            n, a = divmod(x*x, q)
            assert x > 0 and (x+d*v)**2 == a+(n+j)*q
            pairs[a].append((n+j-56, n))
            stats["pairs"] += 1
    peak = 0
    for a, intervals in pairs.items():
        if len(intervals) <= peak and len(intervals) < need:
            continue
        events = Counter()
        for lo, hi in intervals:
            events[lo] += 1
            events[hi+1] -= 1
        active, prev = 0, None
        for k, delta in sorted(events.items()):
            if active >= need:
                for start in range(prev,k):
                    A = a+q*start
                    indices = tuple(i for i in range(57)
                                    if (y := A+i*q) >= 0 and isqrt(y)**2 == y)
                    stats["full windows tested"] += 1
                    stats["max squares there"] = max(stats["max squares there"],len(indices))
                    if len(indices) >= 13:
                        wins.append((q,A,indices,tuple(isqrt(A+i*q) for i in indices)))
            active += delta
            peak = max(peak,active)
            prev = k
    peak_hist[peak] += 1
    stats["steps below required simultaneous pairs"] += peak < need

assert stats["steps"] == 19489
print("exact projected-pair scan:", dict(stats))
print("steps by maximum simultaneous pairs in a common 57-window:", sorted(peak_hist.items()))
print("winning windows (q,a,indices,roots):", wins[:10], "total:", len(wins))
```
