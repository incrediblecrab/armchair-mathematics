```python
from collections import Counter, defaultdict
from math import gcd, isqrt

# Independent end-to-end check to 10^9, without using the earlier cofactor
# table, two-/three-prime inequalities, or q/R^2 sweep.
Q = 10**9
cap = next(z for z in range(1, 1000) if 512*z**24 >= 7**28*Q**3) - 1
primes = [p for p in range(3, cap+1, 2)
          if all(p % k for k in range(3, isqrt(p)+1, 2))]
powers = []
for p in primes:
    row, z = [], p
    while z <= cap:
        row.append(z)
        z *= p
    powers.append(row)

stats = Counter()
wins = []
def scan(q, d):
    # At most eight possible residues modulo d. Thirteen roots force
    # at least five unordered pairs whose endpoints agree modulo d.
    B = q//d
    vmax = isqrt(56*q-1)//d
    if not vmax:
        stats["diameter alone"] += 1
        return
    by_class = defaultdict(list)
    for v in range(1, vmax+1):
        dv2 = d*v*v
        g = gcd(B, 2*v)
        if dv2 % g:
            continue
        period = 2*v//g
        residue = (dv2//g * pow(B//g, -1, period)) % period if period > 1 else 0
        jmin = dv2//B + 1
        for j in range(jmin+(residue-jmin)%period, 57, period):
            x = (j*B-dv2)//(2*v)
            if gcd(x, q) != 1:
                continue
            n, a = divmod(x*x, q)
            assert x > 0 and (x+d*v)**2 == a+q*(n+j)
            by_class[a].append((n+j-56, n))
    reached = False
    for a, intervals in by_class.items():
        if len(intervals) < 5:
            continue
        ev = Counter()
        for lo, hi in intervals:
            ev[lo] += 1
            ev[hi+1] -= 1
        active, prev = 0, None
        for k, delta in sorted(ev.items()):
            if active >= 5:
                reached = True
                for start in range(prev, k):
                    A = a+q*start
                    ix = tuple(i for i in range(57) if
                               (s := A+q*i) >= 0 and isqrt(s)**2 == s)
                    stats["full windows"] += 1
                    stats["max squares in full windows"] = max(
                        stats["max squares in full windows"], len(ix))
                    if len(ix) >= 13:
                        wins.append((q,A,ix))
            active += delta
            prev = k
    stats["five pairs reached" if reached else "below five pairs"] += 1

def visit(start=0, odd=1, factors=()):
    if len(factors) >= 3:
        f1, f2, f3 = sorted(factors, reverse=True)[:3]
        p2, p3 = f1*f2, f1*f2*f3
        t = 1
        while odd*t <= Q:
            q = odd*t
            r2 = 1 if t <= 2 else 2 if t == 4 else 4
            if q > 640 and (r2 << len(factors)) >= 32:
                stats["generated"] += 1
                d = min(2,t)*p3
                if t == 4:
                    d = max(d, t*p2)
                if t >= 8:
                    d = max(d, (t//2)*p2, t*f1)
                scan(q,d)
            t *= 2
    for i in range(start,len(primes)):
        if odd*primes[i] > Q:
            break
        for z in powers[i]:
            if odd*z > Q:
                break
            visit(i+1, odd*z, factors+(z,))

visit()
print("odd prime-power ceiling:", cap)
print("filter counts:", dict(stats))
print("counterexamples:", wins[:10], "total:", len(wins))
assert stats["generated"] == 1187091
assert stats["generated"] == sum(stats[k] for k in
                                 ("diameter alone","below five pairs","five pairs reached"))
```
