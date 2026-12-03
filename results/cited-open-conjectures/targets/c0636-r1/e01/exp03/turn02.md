```python
from itertools import accumulate
from math import isqrt
from operator import sub
from time import monotonic

def test_band(n):
    m = 5*n
    a, b = 2*m-1, 3*m-1
    T = (5*m*m-5*m+4)//2
    R = isqrt(5*m*m*(6*m+1)//12)

    g = [1]
    for r in range(1, m+1):
        old = 5*m*(r-1)
        h = min(T, 5*m*r//2)
        stop = min(h, old)
        if stop >= len(g):
            g.extend(reversed(g[old-stop:old-len(g)+1]))
        g.extend([0]*(h+1-len(g)))
        lag = 5*m+r
        if lag <= h:
            g[lag:] = map(sub, g[lag:], g[:-lag])
        for i in range(r):
            g[i::r] = accumulate(g[i::r])

    for t in range(T, 1, -1):
        g[t] += g[t-2] - 2*g[t-1]
    g[1] -= 2*g[0]

    def shifted(magnitudes):
        for s in (a, b):
            for i in range(s):
                magnitudes[i::s] = accumulate(magnitudes[i::s])
        return magnitudes[T-R:T+1]

    A = shifted([max(0,c) for c in g])
    B = shifted([max(0,-c) for c in g])
    assert min(A) > 0
    worst = R
    ties = 1
    for z in range(R-1, -1, -1):
        diff = B[z]*A[worst] - B[worst]*A[z]
        if diff > 0:
            worst, ties = z, 1
        elif diff == 0:
            ties += 1
    k = T-R+worst

    # Certify the extremum's two sums independently by literal shift enumeration.
    pos = neg = 0
    for u in range(k, -1, -a):
        for t in range(u, -1, -b):
            c = g[t]
            if c > 0:
                pos += c
            else:
                neg -= c
    assert (pos,neg) == (A[worst],B[worst])
    nonpositive = sum(x <= y for x,y in zip(A,B))
    print("n,T,count,worst_offset,ties,floor(1e6*max_loss),nonpositive:",
          n,T,R+1,T-k,ties,10**6*neg//pos,nonpositive,flush=True)
    if n <= 5 or neg >= pos:
        print("worst n,k,C(k),A,B,net:",n,k,g[k],pos,neg,pos-neg,flush=True)
    return neg > pos

start = monotonic()
for n in [*range(1,11), *range(63,70), *range(71,80)]:
    if monotonic()-start > 235:
        break
    if test_band(n):
        break
```
