```python
from collections import Counter
from functools import lru_cache

def ceildiv(x, y):
    return -(-x // y)

# Count one-witness star members by fixing zeros, without correlation bounds.
# Row 1: the only b-window is the prescribed one. Fix zeros at both ends
# of its complement and at gaps <= b between them, using ceil((m-1)/b).
# Either forbid a-windows in row 2, or forbid b-windows in rows 0 and 2.
# In row 0 the zeros b-1, 2b-1, ..., m-1 avoid the prescribed a-window.
def zero_cost(m, a, b):
    return ceildiv(m-1, b) + min(ceildiv(m, a), 2*ceildiv(m, b))

@lru_cache(None)
def row(m, b):
    w = m+1
    trace = 0
    for i in range(b+1):
        v = [0]*(b+1)
        v[i] = 1
        for _ in range(m):
            v = [sum(v), *v[:b-1], (v[b-1]+v[b]) << w]
        trace += v[i]
    H = [(trace >> (w*j)) % (1 << w) for j in range(m+1)]
    assert sum(H) == 1 << m and sum(j*v for j,v in enumerate(H)) == m << (m-b)
    return H

@lru_cache(None)
def high_upper(m, b):
    w = 3*m+1
    P = sum(v << (w*j) for j,v in enumerate(row(m,b)))**3
    return sum((P >> (w*j)) % (1 << w) for j in range(3*m//2+1, 3*m+1))

stats = Counter()
exceptions = []
last = {}
for m in range(4,109):
    if not m % 3:
        continue
    for b in range(3,m):
        for a in range(2,b):
            n, k, h = 3*m, a+b, 3*m//2+1
            q = zero_cost(m,a,b)
            star = 1 << (n-k)
            assert q <= n-k
            lost = star >> q
            if n-k < h:
                cert = "no high outsider"
            elif b >= q+2:
                cert = "two orientations"
            elif k*(h-k-q) >= n:
                cert = "entropy"
            else:
                add = high_upper(m,b)*(n-h)//n
                if add <= lost:
                    cert = "row upper vs fixed zeros"
                else:
                    # Row 2 has no a-window, row 1 has exactly one b-window
                    # at the prescribed position, row 0 contains fixed a.
                    assert row(m,b)[1] % m == 0
                    loss = (row(m,b)[1]//m)*row(m,a)[0] << (m-a)
                    if add <= loss:
                        cert = "row upper vs row counts"
                    else:
                        cert = "unresolved"
                        exceptions.append((m,a,b,add,loss))
            stats[cert] += 1
            last[cert] = max(last.get(cert,(0,0,0)),(m,a,b))
print("Counts and largest (m,a,b) for each certificate:",
      [(s,stats[s],last[s]) for s in stats])
print("Exceptions:",exceptions)

# Symbolic affine bounds for all m >= 109. If the two-orientation test
# fails, b <= q+1, hence k+q <= 3q+1. Entropy suffices whenever
# k+q+3m/k <= 3m/2. For each of three ranges, verify the slope and the
# initial margin of that inequality using rationals.
from fractions import Fraction as F
for desc,slope,constant in [
    ("b=3,k=5", F(1,2)+F(1,3)+F(3,5), 2+5),
    ("4<=b<=9,6<=k<=17", F(1,2)+F(1,4)+F(3,6), 2+17),
    ("b>=10, pair test fails, q<=3m/10+3", F(9,10)+F(3,12), 10),
]:
    gap = F(3,2)-slope
    assert gap > 0 and gap*109 >= constant
    print(desc, "entropy margin >=", gap, "* m -", constant,
          "; at 109:", gap*109-constant)
```
