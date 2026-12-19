```python
from math import gcd, isqrt, prod
from collections import Counter
from functools import lru_cache
from sympy import divisors, factorint

W = 56
minimum = 6469693230  # product of the first ten primes
stats = Counter()
maxima = Counter()
seeds = set()
windows = set()

@lru_cache(None)
def small_divs(n):
    return tuple(int(d) for d in divisors(n) if d*d <= n)

@lru_cache(None)
def powers(n):
    return tuple(sorted(int(p**e) for p,e in factorint(n).items()))

def hits(q, a):
    return [i for i in range(57) if (s := a+i*q) >= 0 and isqrt(s)**2 == s]

def retain(R, P, C, k1, l1, k2, l2, H):
    if gcd(P*C, R) != 1 or R*P*C < minimum:
        return
    rp = powers(R)
    rest = sorted(powers(P) + powers(C))
    if len(rp)+len(rest) != 10:
        return
    if len(rp) == 1 and sum(t < R for t in rest) > 1:
        return
    if len(rp) == 2 and rest[0] <= rp[-1]:
        return
    stats["ten_prime_ordered_ratios"] += 1
    T = R*P*C
    c = 2 if T%2 == 0 else 1
    q = c*c*T
    doubled = [c*abs(R*P*k1-C*l1), c*(R*P*k1+C*l1),
               c*abs(P*k2-R*C*l2), c*(P*k2+R*C*l2)]
    if any(v%2 for v in doubled):
        return
    roots = tuple(v//2 for v in doubled)
    if gcd(roots[0], q) != 1:
        return
    s0,s1,s2,s3 = [v*v for v in roots]
    assert (s1-s0, s2-s0, s3-s2) == (k1*l1*q, H*q, k2*l2*q)
    lo, hi = min(s0,s2), max(s1,s3)
    span, rem = divmod(hi-lo,q)
    assert rem == 0 and span <= W
    seeds.add((q,tuple(sorted(roots))))
    for j in range(W-span+1):
        windows.add((q,lo-j*q))

# Swapping the two pairs AND P,C preserves the orientation (RP,C),(P,RC);
# hence g1 <= g2 suffices. Both signs of K are restored for reconstruction.
for g1 in range(1, W+1):
    for g2 in range(g1, W+1):
        n = g1*g2
        splits = [(k1,g1//k1,k2,g2//k2,k1*(g2//k2))
                  for k1 in range(1,g1+1) if g1%k1 == 0
                  for k2 in range(1,g2+1) if g2%k2 == 0]
        for K0 in range((g2-g1)%2, 2*W-g1-g2+1, 2):
            J = (K0*K0-g1*g1-g2*g2)//2
            M = J*J-n*n
            if M == 0:
                stats["zero_product_gap_triples_deferred"] += 1
                continue
            stats["nonzero_product_gap_triples"] += 1
            # t=alpha*R, z=alpha*y.  (t^2+J-z)(t^2+J+z)=M.
            tz = set()
            for d in small_divs(abs(M)):
                e = M//d
                if (d+e)%2:
                    continue
                for center in {(d+e)//2, -(d+e)//2}:
                    sq = center-J
                    if sq >= 4 and (t := isqrt(sq))**2 == sq:
                        z = abs(e-d)//2
                        assert z*z == t**4+2*J*t*t+n*n
                        tz.add((t,z))
            stats["factor_pair_square_solutions"] += len(tz)
            for t,z in tz:
                for k1,l1,k2,l2,alpha in splits:
                    R, rem = divmod(t,alpha)
                    if rem or R < 2 or z%alpha or len(powers(R)) not in (1,2):
                        continue
                    y = z//alpha
                    A, D = k2*k2-(R*k1)**2, (R*l2)**2-l1*l1
                    assert y*y == K0*K0*R*R-A*D
                    stats["usable_discriminants"] += 1
                    maxima["R"] = max(maxima["R"],R)
                    for K in {K0,-K0}:
                        H = (K-g2+g1)//2
                        assert g1-W <= H <= W-g2
                        if A:
                            ratios = {(K*R+y,A), (K*R-y,A)}
                        elif K:
                            ratios = {(D,2*K*R)}
                        else:
                            assert D != 0
                            ratios = set()
                        for num,den in ratios:
                            if num*den <= 0:
                                continue
                            h = gcd(num,den)
                            P,C = abs(num)//h,abs(den)//h
                            assert A*P*P-2*K*R*P*C+D*C*C == 0
                            stats["positive_reduced_ratios"] += 1
                            if gcd(R,P*C) == 1:
                                maxima["coprime_RPC"] = max(maxima["coprime_RPC"], R*P*C)
                            retain(R,P,C,k1,l1,k2,l2,H)

hist = Counter()
for q,a in sorted(windows):
    ix = hits(q,a)
    hist[len(ix)] += 1
    if len(ix) >= 13:
        print("COUNTEREXAMPLE", q,a,ix,[isqrt(a+i*q) for i in ix])
        break
print("nonzero product:", sorted(stats.items()))
print("maxima:", sorted(maxima.items()))
print("distinct seeds, windows, hit histogram:",len(seeds),len(windows),sorted(hist.items()))
print("benchmark:",hits(24,1))
```
