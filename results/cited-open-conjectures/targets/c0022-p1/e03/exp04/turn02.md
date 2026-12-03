```python
from math import comb, isqrt

# If Q is perfect with s=2r-1, every r-set lies in exactly one
# minimum-word support. The supports through a fixed (r-1)-set
# partition the remaining p-r+1 coordinates into r-sets, so p+1=m*r.
# For m>=10, V(p,r-1) <= 9**(r-1)*(10/9)**p. Relative to the
# required volume its upper bound decreases in p, and at p=10*r-1
# it equals (1/5)*(10**10/(2**5*9**9))**r.
assert 10**2 < 2 * 9**2 and 10**10 < 2**5 * 9**9

hits = []
tested = 0
for m in range(2, 10):
    # V(m*r-1,r-1) >= binom(m*r,r)/m. The successive ratio of
    # binom(m*r,r) is m*prod((m*r+i)/((m-1)*r+i), i=1,...,m-1),
    # increasing in r. These two integer tests certify the entire tail.
    for r0 in range(1, 1025):
        a = comb(m*r0, r0)
        b = comb(m*(r0+1), r0+1)
        if 4*a*a > m*m*(1 << (m*r0)) and b*b > (1 << m)*a*a:
            break
    else:
        raise AssertionError(f"unclosed tail m={m}")
    count = 0
    for r in range(1, r0):
        p = m*r-1
        if p % 8 != 7 or any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        count += 1
        volume = sum(comb(p, j) for j in range(r))
        if volume == 1 << ((p-1)//2):
            hits.append((p, 2*r-1, m, volume))
    tested += count
    print(f"m={m}: tail excluded for r>={r0}; smaller prime candidates={count}")
print("finite (p,r) pairs checked:", tested)
print("all hits (p,s,m,volume):", sorted(hits))
```
