```python
from math import gcd, isqrt, prod
from collections import Counter

W = 56
F = [(k, l, k*l) for k in range(1, W+1) for l in range(1, W//k+1)]
minimum = prod((2, 3, 5, 7, 11, 13, 17, 19, 23, 29))

# No deleted power switches: C|A and P|D. With exactly one zero
# coefficient the other divisor bound is replaced by 2|K| <= 220.
full = Counter()
full_bound = 0
for k1, l1, g1 in F:
    for k2, l2, g2 in F:
        A, D = k2*k2-k1*k1, l2*l2-l1*l1
        if A and D:
            full["both_nonzero"] += 1
            bound = abs(A*D)
        elif A or D:
            full["one_zero"] += 1
            bound = 2*(2*W-g1-g2)*abs(A or D)
        else:
            assert (k1,l1) == (k2,l2)
            full["identical"] += 1
            continue
        full_bound = max(full_bound, bound)
assert full_bound < minimum
print("no-switch coefficient cases, upper bound on PC:", sorted(full.items()), full_bound)

# Vanishing factor product for (RP,C),(P,RC): a common endpoint gives
# (R*k1 - e*k2)P = (e*s2*R*l2 - s1*l1)C, with e,s1,s2 in {-1,+1}.
# Unless both pairs are identical, P,C <= W*(R+1). For x the larger
# deleted power, x^8 <= PC and R <= x^2, so x^2*(x^2-W) <= W.
assert 8**2*(8**2-W) > W  # left side increases for x >= 8
small_powers = (2,3,4,5,7)
Rs = set(small_powers) | {u*v for u in small_powers for v in small_powers
                          if u < v and gcd(u,v) == 1}
size_bound = max(R*(W*(R+1))**2 for R in Rs)
assert size_bound < minimum

zero_tags = set()
counts = Counter()
largest = 0
for R in sorted(Rs):
    for k1,l1,g1 in F:
        for k2,l2,g2 in F:
            if g1 > g2:
                continue
            A, D = k2*k2-(R*k1)**2, (R*l2)**2-l1*l1
            for s1, i1 in ((-1,0),(1,g1)):
                for s2, i2 in ((-1,0),(1,g2)):
                    H = i1-i2
                    if not g1-W <= H <= W-g2:
                        continue
                    K = g2-g1+2*H
                    assert H*(H+g2-g1)*(H-g1)*(H+g2) == 0
                    zero_tags.add((g1,g2,abs(K)))
                    if H == 0 and g1 == g2:
                        continue  # same lower and upper index, not a collision
                    for e in (-1,1):
                        den = R*k1-e*k2
                        num = e*s2*R*l2-s1*l1
                        assert den or num
                        if den*num <= 0:
                            continue
                        d = gcd(num,den)
                        P,C = abs(num)//d,abs(den)//d
                        assert A*P*P - 2*K*R*P*C + D*C*C == 0
                        assert max(P,C) <= W*(R+1)
                        counts["positive_ratio_occurrences"] += 1
                        if gcd(R,P*C) != 1:
                            continue
                        counts["coprime_ratio_occurrences"] += 1
                        T = R*P*C
                        largest = max(largest,T)
                        assert T < minimum
assert len(zero_tags) == 2380
print("zero-product gap triples, R values:",len(zero_tags), sorted(Rs))
print("zero-product size bound, ten-prime minimum:",size_bound,minimum)
print("zero-product counts, largest coprime RPC:",sorted(counts.items()),largest)
print("ten-prime seeded windows in these branches:",0)
print("benchmark (index, root):",[(i,isqrt(1+24*i)) for i in range(57)
                                  if isqrt(1+24*i)**2 == 1+24*i])
```
