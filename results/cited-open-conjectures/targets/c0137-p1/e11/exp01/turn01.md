```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import lcm, prod

# Smyth's bound is the positive root of z^3-z-1; 33/25 lies below it.
assert 33**3 - 33*25**2 - 25**3 < 0 and 33**5 > 4*25**5

primes = (2, 3, 5, 7, 11, 13, 17, 19)
for lo, hi, k in [(2048, 5760, 5), (5760, 92160, 6), (92160, 2**19, 7)]:
    # D >= product(p-1); t/D <= k+1 by telescoping p_i/(p_i-1).
    min_next = prod(p-1 for p in primes[:k+1])
    assert hi <= min_next
    b = 2**(k-2)
    # LA <= U(D) = 4*((k+1)*D)^(b+2)/4^b.
    h = ((4*((k+1)*lo)**(b+2)-1)//4**b).bit_length()
    e = 15*(b+2)
    assert 15*h < lo and (lo+1)**e < 2*lo**e
    print("cutoff [lo,hi), k, min_next, ceil_log2_U(lo), lo-15*h:",
          lo, hi, k, min_next, h, lo-15*h)

# Tail: s=D^(1/3)>80, t<=2D^2 by the prime-power totient formula.
# For integer j=floor(s)>=80, 2*(j+1)^6 < 2^j by induction.
assert 80**3 < 2**19 and 2*81**6 < 2**80 and 82**6 < 2*81**6
# For k>=4, D>=48*8^(k-4), so (2^(k-2))^3 <= (64/48)*D.
assert prod(p-1 for p in primes[:4]) == 48 and primes[4]-1 >= 8
# Hence log2(LA) <= 2*s+2+2*s^2. For s>=80 its ratio to s^3 decreases.
assert 15*(2*80+2+2*80**2) < 80**3
print("tail integer certificate:", 80**3-15*(2*80+2+2*80**2))

N = 6*2047
phi = list(range(N+1))
pf = [[] for _ in range(N+1)]
for p in range(2, N+1):
    if phi[p] == p:
        for t in range(p, N+1, p):
            phi[t] -= phi[t]//p
            pf[t].append(p)

@cache
def norm_on_radical(r):
    # B_t = B_rad(t)(x^(t/rad(t))), so zero insertion preserves the norm.
    # -B_r = product_{q|r, q>1} (1-x^(r/q))^(-mu(q)).
    H = r-phi[r]
    a = [1]+[0]*H
    factors = []
    for j in range(1, len(pf[r])+1):
        for P in combinations(pf[r], j):
            factors.append(((-1)**(j+1), r//prod(P)))
    for sign, d in sorted(factors, reverse=True):
        if sign == 1:
            for i in range(H, d-1, -1):
                a[i] -= a[i-d]
        else:
            for i in range(d, H+1):
                a[i] += a[i-d]
    assert a[0] == 1 and a[-1] == -1 and a == [-v for v in reversed(a)]
    return sum(v*v for v in a)

groups = defaultdict(list)
for t in range(2, N+1):
    if 342 <= phi[t] < 2048:
        groups[phi[t]].append(t)
C1 = {t: norm_on_radical(prod(pf[t])) for G in groups.values() for t in G}
surv = []
pairs = 0
min_margin = None
for D, G in sorted(groups.items()):
    for n, m in combinations(G, 2):
        pairs += 1
        L, C = lcm(n,m), max(C1[n],C1[m])
        R = L**30*C**15
        if (1 << (2*D)) < R:
            surv.append((D,n,m,L,C))
        else:
            row = (2*D-(R-1).bit_length(),D,n,m,L,C)
            if min_margin is None or row < min_margin:
                min_margin = row

print("orders, max_order, groups, nonsingleton_groups, pairs, excluded, survivors:",
      len(C1), max(C1), len(groups), sum(len(G)>1 for G in groups.values()),
      pairs, pairs-len(surv), len(surv))
print("smallest certified whole-bit margin among excluded (margin,D,n,m,L,C):", min_margin)
print("survivors by D:", sorted(Counter(v[0] for v in surv).items()))
print("survivor records (D,n,m,L,C), first 100:", surv[:100])
```
