```python
from math import isqrt
import numpy as np

# If E_b = E_a + E_c, the successive ratios E_{u+1}/E_u show
# m+1 < 2*c*c. Thus a bound on c also bounds N = m+c+1.
# Certify two prime estimates to close the unsearched ranges of c.

B = 1 << 22
small = np.ones(B + 1, dtype=bool)
small[:2] = False
for p in range(2, isqrt(B) + 1):
    if small[p]:
        small[p*p::p] = False
pi = small.cumsum(dtype=np.int32)
start = 1 << 16
x = np.arange(start, B + 1, dtype=np.int32)
margin = x - 10*pi[start:]
worst = int(margin.argmin())
print("Minimum x-10*pi(x) on [65536,2^22]:",
      int(margin[worst]), "at", int(x[worst]), flush=True)
if margin[worst] <= 0:
    start = int(x[np.flatnonzero(margin <= 0)[-1]]) + 1
assert start <= B//2 and np.all(margin[start-int(x[0]):] > 0)
del x, margin, pi

# Induction gives 10*pi(x)<x beyond B: every prime in (ceil(x/2),x]
# divides binom(x,floor(x/2)) < 2^x and exceeds 2^21. Their count is
# < x/21, and ceil(x/2)/10 + x/21 <= (x+1)/20 + x/21 < x/10.
C0 = (start + 1)//2
assert C0 >= 32768
N_bound = 2*C0*C0 + C0
limit = N_bound + 1024
base = np.flatnonzero(small[:isqrt(limit)+1])[1:].tolist()  # odd primes

previous = 2
record = (1, 2, 3)
num_primes = 1
chunk = 1 << 20
for low in range(3, limit+1, 2*chunk):
    length = min(chunk, (limit-low)//2+1)
    high = low + 2*(length-1)
    segment = np.ones(length, dtype=bool)
    for p in base:
        if p*p > high:
            break
        v = max(p*p, ((low+p-1)//p)*p)
        if v % 2 == 0:
            v += p
        segment[(v-low)//2::p] = False
    ids = np.flatnonzero(segment)
    if not len(ids):
        continue
    first = low + 2*int(ids[0])
    if first-previous > record[0]:
        record = (first-previous, previous, first)
    if len(ids) > 1:
        gaps = np.diff(ids)
        j = int(gaps.argmax())
        g = 2*int(gaps[j])
        if g > record[0]:
            left = low + 2*int(ids[j])
            record = (g, left, left+g)
    previous = low + 2*int(ids[-1])
    num_primes += len(ids)

print("C0, bound on N for c<C0, sieved through, pi(limit), last prime:",
      C0, N_bound, limit, num_primes, previous, flush=True)
print("Maximum consecutive-prime gap (gap,left,right):", record, flush=True)
assert previous > N_bound and 12*record[0] <= 5*1025

# Check the integer constants in the large-c exclusion.
# Write k=c-a, s=2a+1 and g=b-a. E_b/E_a < (s+2g)/s gives
# s^2+3gs+2g^2 < 2ks+2k^2, hence s<14k/5 and k>5c/12.
assert 14**2 - 2*14*5 - 2*5**2 > 0
# For c>=1024, E_a>=E_0 and E_c/E_a>=1/(c(c+1)) imply N>c^(3/2):
# E_c/E_0 <= (2c+1) exp(-c(c+1)/N), and e^y/y^6 increases for y>=32.
assert 2**32 > 3*32**6
# Every prime dividing binom(N,k) is <=2c+1: a larger prime in the
# numerator interval cannot divide the opposite interval or (2c+1)V.
# Hence (N/k)^k <= binom(N,k) <= N^pi(2c+1).
# For c>=C0, pi(2c+1)<=c/5. If a<c/3 then k>2c/3, and
# the bound would force k>=N^(7/10)>c. Otherwise N>2c^2/9 and
# k<=2c/3; the bound forces k>=N^(13/25)>2c/3 whenever c>12288.
assert 3*7 > 2*10 and C0 > 3*2**12
print("Certified prime estimates and constants for exclusions:",
      "1025 <= c <", C0, "by prime gaps; c >=", C0, "by binomial size.")
```
