```python
from fractions import Fraction
from itertools import groupby
from sympy import primerange

# Same q, s and endpoint family. Try to exclude whole ranks at once:
# if any mask has C >= m, choose m roots and encode their signs at
# d = 4,3,5,...,p_m. Write A=sum(log2(d)), so 2**A = q/2.
# Normalize each sign coordinate by sqrt(log2(d)/A).
#
# For endpoint root difference H and sum T, HT=qs. The agreeing d's
# divide each pair's difference (<=H); the disagreeing d's divide its
# sum (<=2T). Thus each off-diagonal Gram entry t obeys |t-c|<=w,
# w=log2(4s)/A, c=2*log2(H)/A-1-w<0 since H^2<=qs.
# The mean of t is >= -1/(m-1) by positivity of the Gram matrix.
# Consequently mean(t^2) <= w^2-2c/(m-1)-c^2 <= w^2+1/(m-1)^2.
#
# The sign matrix is square because k=m. Its row and column Gram
# matrices have equal squared Frobenius distance from the identity.
# The column diagonal is m*log2(d)/A. Keeping only that diagonal yields
# D := sum_{i<j}(log2(d_i)-log2(d_j))^2
#      <= (m-1)*log2(4s)^2 + A^2/(m-1).

M = 2**16
B = 1024
odd = list(map(int, primerange(3, 10**6)))
assert len(odd) >= M
ds = [3, 4, *odd[1:M-2]]  # Sorted coordinates through rank M-1.
assert len(ds) == M-1 and ds == sorted(ds)

def logbin(x):
    return (x**B).bit_length()-1  # floor(B*log2(x)), exactly

def intervals(xs):
    return [(g[0], g[-1]) for _, grp in groupby(enumerate(xs), lambda z: z[1]-z[0])
            if (g := [x for _, x in grp])]

vsum = vsq = pair_sq = pair_diff = 0
excluded, unresolved = [], []
margin = {}
for m, d in enumerate(ds, 1):
    v = logbin(d)
    pair_sq += (m-1)*v*v - 2*v*vsum + vsq
    pair_diff += (m-1)*v - vsum
    vsum += v
    vsq += v*v
    if m < 5:
        continue
    h = m//2
    s = h*(3*h + (1 if m%2 else -1))//2 - 1
    # For bin difference z>=0, the true scaled squared difference
    # is >= z*z-2*z. Round both terms on the necessary RHS upwards.
    lhs = (m-1)*(pair_sq-2*pair_diff)
    rhs = (m-1)**2*(logbin(4*s)+1)**2 + (vsum+m)**2
    (excluded if lhs > rhs else unresolved).append(m)
    margin[m] = lhs-rhs

print("Finite exact Gram exclusions:", intervals(excluded))
print("Not excluded by Gram test:", intervals(unresolved))
cut = max(unresolved)+1 if unresolved else 5
print("Integer certificate margins near final cutoff:",
      [(m, margin[m]) for m in range(cut-2, cut+3)])
print("Minimum integer certificate margin on final excluded interval:",
      min(margin[m] for m in range(cut, M)))

# Uniform tail: mu=A/m >= log2(m)-2 since prod(d)>=m!>=(m/4)^m.
# If m>=2^16 then mu>=14. The first 48 d's are <=256, so their
# column diagonal deviations alone have squared sum >=48*(1-8/14)^2.
# But 4s<=2m^2 gives log2(4s)/mu <= (2*16+1)/(16-2).
assert ds[47] <= 256
tail_lower = 48*(1-Fraction(8,14))**2
tail_upper = Fraction(33,14)**2 + Fraction(M,M-1)
assert tail_lower > tail_upper
print("All m >= 65536 excluded: d_48 =", ds[47],
      "Gram deviation >=", tail_lower, "but <=", tail_upper)
```
