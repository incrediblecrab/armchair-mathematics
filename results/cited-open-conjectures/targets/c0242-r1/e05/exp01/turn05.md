```python
from fractions import Fraction

n = 8195
# Turn 4: the sole normalized assignment is zero on all three blocks.
left_end, center_start, center_end, right_start = 2214, 3121, 5074, 5981
assert center_end == n-center_start and right_start == n-left_end
first, last = left_end+1, center_start-1

# Let t be the largest min(k,n-k) with F(k)=1. Reflect so F(t)=1.
# For u=n-2t, test with n-t-k: twice its pairing is u*M0 + M1.
# After multiplication by (-1)^t, the weights at t-j and n-t+j
# are (-1)^j times (u+j)*C(n,t-j) and j*C(n,t-j), respectively.
# Thus j=0 contributes exactly u*C(n,t), and only odd j can cancel it.
# A negative pair at folded index k=t-j costs at most (n-2k)*C(n,k).

negative_by_parity = [0, 0]
c = 1
excluded = []
worst_num, worst_den, worst_t = 0, 1, None
for t in range(last+1):
    if t >= first:
        main = (n-2*t)*c
        negative = negative_by_parity[1-(t & 1)]
        assert main > negative, (t, "linear test did not force zero")
        excluded.append(t)
        if negative*worst_den > worst_num*main:
            worst_num, worst_den, worst_t = negative, main, t
        negative_by_parity[t & 1] += main
    c, rem = divmod(c*(n-t), t+1)
    assert rem == 0

assert excluded == list(range(first, last+1))
print("Excluded every possible innermost selected pair:", (first, last),
      "inclusive;", len(excluded), "pairs.")
print("Worst cancellation fraction at t =", worst_t,
      "; floor(10^6 * fraction) =", 10**6*worst_num//worst_den)

# Compact certificate independent of the binomial summation:
# C(n,t-j)/C(n,t) <= q^j, and (n-2t) >= umin throughout.
q = Fraction(last, n-last+1)
umin = n-2*last
upper = q/(1-q*q) + Fraction(2, umin)*q*(1+q*q)/(1-q*q)**2
assert Fraction(worst_num, worst_den) <= upper < 1
print("Uniform cancellation bound: q =", q, "umin =", umin,
      "upper =", upper, "strict margin =", 1-upper)

# Recompute the four integer moments of both full survivors.
moments = [0]*4
c = 1
for k in range(n+1):
    a = (-1 if k & 1 else 1)*c
    for j in range(4):
        moments[j] += a*(n-2*k)**j
    c, rem = divmod(c*(n-k), k+1)
    assert rem == 0
assert moments == [0]*4
print("Full survivors: F identically 0 (normalized), or its complement.")
print("M_0 through M_3:", [0]*4, "and", moments)
```
