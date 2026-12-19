```python
from math import comb, lcm
from collections import Counter

# Independent rectangle certificate for the whole family. Write s=c-a.
# V=C(M+a+s,s) increases with each of M,a,s, and V divides no claim:
# the necessary upper bound is V <= K*lcm(1,...,2c).
S = 1 << 17
L = [1]
for c in range(1, 513):
    L.append(lcm(L[-1], 2*c-1, 2*c))

counts = Counter()
covered = 0
stack = [(6, S-2, 1, 3*(S-2)//2-1)]
while stack:
    p, q, i, j = stack.pop()  # even s in [p,q], radius a in [i,j]
    j = min(j, 3*q//2-1)
    if i > j:
        continue
    C = q+j
    K = (2*C+1)*q*(2*j+q+1)
    M0 = max(4098, 2*i*i+1, p*(2*i+p+1)//K.bit_length()+1)
    if C <= 512:
        ok = comb(M0+i+p, p) > K*L[C]
        kind = "exact binomial/lcm rectangles"
    else:
        base = 2*(M0+i+1)//(q+1)
        ok = ((base.bit_length()-1)*p >= 4*C+K.bit_length()
              or base**p > K << (4*C))
        kind = "power-bound rectangles"
    if ok:
        counts[kind] += 1
        covered += sum(max(0, min(j, 3*s//2-1)-i+1) for s in range(p,q+1,2))
    elif p == q and i == j:
        raise AssertionError(("uncertified singleton", p, i))
    elif p != q and q-p >= j-i:
        h = 2*((p+q)//4)
        stack.extend(((p,h,i,j), (h+2,q,i,j)))
    else:
        h = (i+j)//2
        stack.extend(((p,q,i,h), (p,q,h+1,j)))

assert covered == sum(3*s//2-1 for s in range(6,S,2))
print("6 <= even s < 131072:", covered, "distinct (s,a) excluded;", dict(counts))

# If S*2^j <= s < 2*S*2^j, log2 K < 63+3j <= 64*2^j <= s/2048.
# Thus M > s^2/ln K > 2048s. But V > (M/s)^s and
# V <= K*4^(2c) < 2^s*4^(5s) = 2048^s.
assert (5*2*S)**3 < 2**63 and 64*2048 == S and 2*4**5 == 2048
print("s >= 131072: uniform contradiction; no upper bound on the dimension.")
```
