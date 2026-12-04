```python
from collections import defaultdict
from itertools import combinations
from math import comb, gcd, isqrt, lcm
import numpy as np

def last_binom_at_most(k, bound):
    lo, hi = k - 1, k
    while comb(hi, k) <= bound:
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        m = (lo + hi) // 2
        if comb(m, k) <= bound:
            lo = m
        else:
            hi = m
    return lo

# Parity audit. Reflect so the left margin A is at most the right margin.
# Write T=N-2A, X=A+T, offsets s_i=t_i-A, W=s_4, and
# L=max_i min(s_i,T-s_i). Then W<=T and 2L<=T.
# If T>=4L, one of [0,L],[T-L,T] contains at least three nodes.
# Reflect about T/2 if needed to put this cluster on the left. Take its
# two rightmost nodes p<q. On [p,q], the product of distances to the
# other three nodes has logarithmic derivative >=1/L-2/(T-2L)>=0.
# Thus |D_q|>=|D_p| while the binomial strictly increases: impossible.
# This proves T<4L without a parity assumption.
#
# At a node of depth L, R=C(X,L)/C(A+L,L)=|D_0/D_i|. Its reduced
# numerator and denominator are <=W^3 (cancel the common distance s_i).
# The gcd of the two binomials divides lcm(1,...,T): each p-power level
# contributes at most one to either valuation, and levels p^j>T can
# contribute to only one side, since the two disjoint numerator intervals
# of length L lie in a single interval of length T.
#
# Hence C(X,L)<=(4L)^3*lcm(1,...,T). Using lcm(1,...,T)<=4^T and
# C(X,L)>=(X/L)^L, for L>=51 we get X<512L. Also A>=L: otherwise
# R>=((A+T)/(A+L))^L >= (3/2)^L > (4L)^3.
assert (4*51)**3 < 2**51 and 2*52**3 < 3*51**3
assert 3**51 > (4*51)**3 * 2**51

# R >= (1+1/512)^L. At L=32768 this exceeds 2^64 by Bernoulli
# applied in 64 blocks of 512, and thereafter grows faster than (4L)^3.
assert (4*32768)**3 < 2**64 and 512*32769**3 < 513*32768**3
E = 512 * 32767
prime = bytearray(b"\x01") * (E + 1)
prime[:2] = b"\0\0"
for p in range(2, isqrt(E) + 1):
    if prime[p]:
        prime[p*p::p] = bytes((E-p*p)//p + 1)

def longest_prime_free(end):
    ps = np.flatnonzero(np.frombuffer(prime, dtype=np.uint8, count=end+1))
    return max(int(ps[0])-1, int(np.diff(ps).max())-1, end-int(ps[-1]))

# For A>=L every prime in [X-L+1,X] exceeds T. It could not cancel
# in R or divide its reduced numerator, a divisor of three distances.
l1 = longest_prime_free(E)
l2 = longest_prime_free(512*l1)
lc = [1]
for v in range(1, max(400, 4*l2)+1):
    lc.append(lcm(lc[-1], v))
last_x = max(last_binom_at_most(L, (4*L-1)**3 * lc[4*L-1])
             for L in range(51, l2+1))
l3 = longest_prime_free(last_x)
print("Parity-independent cutoff: (X upper bound, longest prime-free run):",
      [(E, l1), (512*l1, l2), (last_x, l3)], flush=True)
assert l3 < 51

# Enumerate W<=200, independently of any dimension cutoff. Since
# |D_4|>|D_3| we need T<s_3+W<400. At the deepest node L>T/4.
# For fixed T this bounds X exactly by inverting a binomial inequality.
Ts = range(8, 400)
xmax = {T: last_binom_at_most(T//4+1, min(T,200)**3 * lc[T]) for T in Ts}
largest_prime_factor = [0] * (max(xmax.values()) + 1)
for p in range(2, len(largest_prime_factor)):
    if prime[p]:
        for m in range(p, len(largest_prime_factor), p):
            largest_prime_factor[m] = p

# Index exact ratios by offset and reduced fraction. L itself can be odd
# when the deepest even offset lies on the right and T is odd.
index = defaultdict(list)
for T in Ts:
    Lmin, cap, run = T//4 + 1, min(T,200)**3, 0
    for X in range(1, xmax[T]+1):
        run = run + 1 if largest_prime_factor[X] <= T else 0
        if X < T or run < Lmin:
            continue
        A = X-T
        for L in range(Lmin, min(T//2, run, 200)+1):
            u, v = comb(X,L), comb(A+L,L)
            g = gcd(u,v)
            u, v = u//g, v//g
            if max(u,v) > cap:
                continue
            for s in {L,T-L}:
                if s <= 200 and s % 2 == 0:
                    index[s,u,v].append((T,A))

def full_moments(n, cuts):
    F, choose = 0, 1
    centered, raw = [0]*4, [0]*4
    for k in range(n+1):
        if F:
            w = -choose if k % 2 else choose
            for j in range(4):
                centered[j] += w*(2*k-n)**j
                raw[j] += w*k**j
        if k in cuts:
            F ^= 1
        choose = choose*(n-k)//(k+1)
    return tuple(centered), tuple(raw)

patterns = ordered = deepest_hits = 0
matches = []
for a,b,c,W in combinations(range(2,201,2), 4):
    s = (0,a,b,c,W)
    d = (a*b*c*W, a*(b-a)*(c-a)*(W-a), b*(b-a)*(c-b)*(W-b),
         c*(c-a)*(c-b)*(W-c), W*(W-a)*(W-b)*(W-c))
    # A<=B implies d[0]>=d[4]; break equality ties by reversal.
    if d[0] < d[4]:
        continue
    gaps = (a,b-a,c-b,W-c)
    if d[0] == d[4] and gaps > gaps[::-1]:
        continue
    patterns += 1

    # For i<j, C(N,A+s_j)>C(N,A+s_i) iff T>s_i+s_j.
    lo, hi = W, W+c-1
    for j in range(1,5):
        for i in range(j):
            mid = s[i]+s[j]
            if d[i] >= d[j]:
                lo = max(lo, mid + (d[i] > d[j]))
            if d[i] <= d[j]:
                hi = min(hi, mid - (d[i] < d[j]))
        if lo > hi:
            break
    if lo > hi:
        continue
    ordered += 1
    for i in range(1,5):
        g = gcd(d[0],d[i])
        for T,A in index.get((s[i],d[0]//g,d[i]//g), ()):
            if not lo <= T <= hi:
                continue
            depths = tuple(min(v,T-v) for v in s)
            if i != depths.index(max(depths)):
                continue
            deepest_hits += 1
            if all(d[j]*comb(A+T,z) == d[0]*comb(A+z,z)
                   for j,z in enumerate(depths)):
                n = 2*A+T+1
                cuts = tuple(A+v for v in s)
                centered, raw = full_moments(n,cuts)
                assert centered == raw == (0,0,0,0)
                matches.append((n,cuts,centered,raw))

palindromes = sum(1 for a in range(1,50) for b in range(1,51-a))
assert patterns == (comb(100,4)+palindromes)//2
print("Patterns up to reversal:", patterns)
print("Patterns admitting the required binomial ordering:", ordered)
print("Exact deepest-node margin candidates after ordering:", deepest_hits)
print("All matches (n, cuts, full centered moments, full raw moments):", matches)
```
