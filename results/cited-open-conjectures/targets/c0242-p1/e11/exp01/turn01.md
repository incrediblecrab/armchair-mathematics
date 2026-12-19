```python
from itertools import product
from math import comb
from sympy import primerange

n = 8198

def stride_masks(m, p):
    w = [(-1)**i * comb(m, i) for i in range(m + 1)]
    return [b for b in product(range(2), repeat=m+1)
            if sum(x*y for x, y in zip(b, w)) % p == 0]

s2, s7, s12 = (stride_masks(m, p) for m, p in [(2,4099),(7,1171),(12,683)])
print("order 8198 masks:", s2)
print("order 8197 mask count, all palindromes:", len(s7), all(b == b[::-1] for b in s7))
print("order 8196 masks before and after zero endpoints:", len(s12),
      sum(b[0] == b[-1] == 0 for b in s12))
assert s2 == [(0,0,0),(1,1,1)] and all(b == b[::-1] for b in s7)

# L[i]=F(i), R[i]=F(8191+i).  Normalization and the two
# palindrome windows give L[0]=L[1]=R[6]=R[7]=0.
counts = [0,0,0]
tails = []
for lb in product(range(2), repeat=6):
    L = (0,0) + lb
    for rb in product(range(2), repeat=6):
        R = rb + (0,0)
        counts[0] += 1
        D = [y-x for x,y in zip(L,R)]
        if any(sum((-1)**j*comb(4,j)*D[h+j] for j in range(5)) % 8191 for h in range(4)):
            continue
        counts[1] += 1
        if any(sum(L[h+j] + R[h+j+1] for j in range(4)) % 2 for h in range(4)):
            continue
        counts[2] += 1
        tails.append((L,R))
print("tail counts (end conditions, mod 8191, also mod 2):", counts)
print("surviving tails:", tails)
assert tails == [((0,)*8,(0,)*8)]

s = [b for b in s12 if b[0] == b[-1] == 0]
# Rows 0 and 2 reflect into one another. Row 1 reflects into itself.
# Project the three masks onto H, without fixing any singleton orientations.
outer = {tuple(x+y for x,y in zip(a,b[::-1])) for a in s for b in s}
middle = {tuple(a[i]+a[12-i] for i in range(6)) for a in s if a[6] == 0}
print("projected stride patterns (joint rows 0,2; row 1):",len(outer),len(middle))
for i in range(1,7):
    print("stride i",i,"possible H at 683i, 683i+1, 683i+2 (center omitted):",
          sorted({b[i] for b in outer}),
          sorted({b[i] for b in middle}) if i<6 else "center",
          sorted({b[12-i] for b in outer}) if i<6 else "reflected")
P = list(reversed(list(primerange(4100,8192))))
print("primes:",len(P),"endpoints:",P[0],P[-1])
print("gaps >=24 (old prime, new prime, gap, following two gaps):",
      [(a,b,a-b,[P[j]-P[j+1] for j in range(i+1,min(i+3,len(P)-1))])
       for i,(a,b) in enumerate(zip(P,P[1:])) if a-b>=24])
```
