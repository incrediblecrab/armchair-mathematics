```python
from collections import Counter, defaultdict
from functools import cache
from math import gcd, isqrt

L = 56
shapes = [(k, l, k*l) for k in range(1, L+1)
          for l in range(1, L//k+1)]
intervals = defaultdict(list)
stats = Counter()

def reduced_splits(A, B, D):
    if A == 0:
        assert D != 0
        if B == 0:
            return
        roots = [(-D, B)]
    else:
        disc = B*B - 4*A*D
        if disc < 0:
            return
        d = isqrt(disc)
        if d*d != disc:
            return
        roots = [(-B+d, 2*A)]
        if d:
            roots.append((-B-d, 2*A))
    for n, m in roots:
        if m < 0:
            n, m = -n, -m
        if 0 < n <= m:  # Fix the same ordering P <= C for both pairs.
            f = gcd(n, m)
            yield n//f, m//f

@cache
def omega(q):
    n, p, count = q, 2, 0
    while p*p <= n:
        if n % p == 0:
            count += 1
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p+2
    return count + int(n > 1)

for i, (k1, l1, g1) in enumerate(shapes):
    for k2, l2, g2 in shapes[:i]:
        A, D = k1*k1-k2*k2, l1*l1-l2*l2
        assert A or D
        # The four offsets relative to v1^2 are 0, -g1, -h, -h-g2.
        for h in range(g1-L, L-g2+1):
            stats["polynomials"] += 1
            B = 2*(g1-g2)-4*h
            for P, C in reduced_splits(A, B, D):
                stats["ordered_positive_ratios"] += 1
                c = 1 if (P*C) % 2 else 2
                q = c*c*P*C
                if omega(q) > 7:
                    continue
                t1, t2 = c*(k1*P+l1*C), c*(k2*P+l2*C)
                if (t1 | t2) & 1:
                    continue
                v1, v2 = t1//2, t2//2
                if gcd(v1, q) != 1 or (g1 == g2 and h == 0):
                    continue
                u1 = c*abs(k1*P-l1*C)//2
                u2 = c*abs(k2*P-l2*C)//2
                assert v1*v1-u1*u1 == q*g1 and v2*v2-u2*u2 == q*g2
                assert v1*v1-v2*v2 == q*h and gcd(v2, q) == 1
                J, r = divmod(v1*v1, q)
                jmin, jmax = max(g1, h+g2), L+min(0, h)
                assert jmin <= jmax
                # Every containing start is a = r+q*z in this closed interval.
                intervals[q, r].append((J-jmax, J-jmin))
                stats["pair_seeds"] += 1
                stats["window_incidences"] += jmax-jmin+1

def merged(segs):
    segs.sort()
    lo, hi = segs[0]
    for x, y in segs[1:]:
        if x > hi+1:
            yield lo, hi
            lo, hi = x, y
        else:
            hi = max(hi, y)
    yield lo, hi

def square(n):
    return n >= 0 and isqrt(n)**2 == n

hist = defaultdict(Counter)
moduli = defaultdict(set)
best = {}
first_win = None
for (q, r), segs in intervals.items():
    group = ("odd" if q % 2 else "even", "large" if q > 10**6 else "small")
    moduli[group].add(q)
    for lo, hi in merged(segs):
        flags = [square(r+q*z) for z in range(lo, hi+L+1)]
        hits = sum(flags[:L+1])
        for j in range(hi-lo+1):
            if j:
                hits += flags[j+L] - flags[j-1]
            hist[group][hits] += 1
            a = r+q*(lo+j)
            key = (-hits, q, abs(a), a)
            if group not in best or key < best[group]:
                best[group] = key
            if hits >= 13 and first_win is None:
                first_win = (q, a, [(n, isqrt(a+n*q)) for n in range(L+1)
                                     if square(a+n*q)])

print("benchmark indices:", [n for n in range(57) if square(1+24*n)])
print("shapes:", len(shapes), "enumeration:", dict(stats))
print("distinct (q,residue):", len(intervals))
print("distinct moduli by omega:", sorted(Counter(
    omega(q) for qs in moduli.values() for q in qs).items()))
for group in sorted(hist):
    minus_hits, q, _, a = best[group]
    print(group, "moduli:", len(moduli[group]), "max q:", max(moduli[group]),
          "distinct-window histogram:", sorted(hist[group].items()))
    print("best (hits,q,a,indices):", -minus_hits, q, a,
          [n for n in range(57) if square(a+n*q)])
print("first win (q,a,index-root pairs):", first_win)
```
