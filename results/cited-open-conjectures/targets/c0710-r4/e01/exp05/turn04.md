```python
from math import isqrt
import numpy as np
from sympy import primerange

H = 10**24
prime_limit = 1600
target = (24*H**4 - 1).bit_length()

# Write f(x)=sqrt(F(x)), F(x)=a+qx(3x-1)/2. Its third derivative is
# -3q^2(24a-q)(6x-1)/(64 F(x)^(5/2)). Off the benchmark its sign is
# strict. Thus the third difference on k-3,...,k, if all four minus
# anchors are squares, is a nonzero integer. It is the integral of
# f'''(k-3+s+t+u) over the unit cube.
#
# The index-2 square gives a Pythagorean triple with hypotenuse w
# and legs A,B=(sqrt(2w^2-v^2) +/- v)/2. Coprimality and reduction
# mod 4 force w,v odd. The larger leg L >= w/sqrt(2), and the smaller
# leg has square (w-L)(w+L) >= w. Hence q=2AB > w^(3/2).
# For x >= k-3 >= 3, F(x) >= q*x^2 and |24a-q| < 24w^2, so
# |f'''(x)| < (27/4)*w^(5/4)/x^4. This bounds k for EVERY w <= H.
R = 27 * 10**30 // 4
assert 4*R == 27 * H * isqrt(isqrt(H))
K = 3 + isqrt(isqrt(R))
assert (K-2)**4 > R
print("inclusive height, inclusive k cap, required bits:", H, K, target)

def anchors(k):
    return (0, 1, 2, k*(3*k-1)//2) + tuple(
        j*(3*j+s)//2 for j in range(k-3, k) for s in (-1, 1))

# A table entry of floor(log2 p) certifies that p divides q(q-24a):
# exclude a=0 mod p, then rule out all slopes other than 0 and 24.
# Each entry depends only on k mod p (all primes used are odd).
tables = []
for p in primerange(3, prime_limit+1):
    x = np.arange(p, dtype=np.int64)
    sq = np.zeros(p, dtype=bool)
    sq[x*x % p] = True
    common = x[(x != 0) & (x != 24 % p) &
               sq[(1+x) % p] & sq[(1+2*x) % p]]
    weight = np.zeros(p, dtype=np.uint16)
    for k in range(p):
        tail = [i % p for i in anchors(k)[3:]]
        if sq[2 % p] and all(sq[i] for i in tail):
            continue  # p dividing a is not ruled out
        r = common
        for i in tail:
            r = r[sq[(1+i*r) % p]]
            if not r.size:
                weight[k] = p.bit_length()-1
                break
    if weight.any():
        tables.append((p, np.tile(weight, 2)))

# Sum exact integer weights on the entire finite k interval.
assert sum(p.bit_length()-1 for p, _ in tables) < 65536
lowest, argmin = 65536, None
unresolved = 0
examples = []
blocksize = 1_000_000
for lo in range(6, K+1, blocksize):
    length = min(blocksize, K+1-lo)
    score = np.zeros(length, dtype=np.uint16)
    for p, doubled in tables:
        offset = lo % p
        pat = doubled[offset:offset+p]
        n = length//p*p
        score[:n].reshape(-1,p)[:] += pat
        score[n:] += pat[:length-n]
    t = int(score.argmin())
    if int(score[t]) < lowest:
        lowest, argmin = int(score[t]), lo+t
    missing = np.flatnonzero(score < target)
    unresolved += len(missing)
    examples.extend((lo+int(i),int(score[i])) for i in missing[:max(0,10-len(examples))])
print("prime cutoff, nonempty prime tables:", prime_limit, len(tables))
print("k values checked, minimum certified bits, first minimizing k:",
      K-5, lowest, argmin)
print("k values not certified at target height, first examples:", unresolved, examples)
if lowest >= target:
    assert 2**lowest >= 24*H**4
    print("All k>=6 excluded for nonbenchmark ten-anchor pairs with w <=", H)
```
