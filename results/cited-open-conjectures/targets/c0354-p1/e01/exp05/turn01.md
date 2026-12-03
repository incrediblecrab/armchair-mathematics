```python
from math import comb
from fractions import Fraction

def binom_row(m):
    row = [1]
    for j in range(m):
        row.append(row[-1] * (m-j) // (j+1))
    return row

def product_bound(t):
    # n=8t-1. Katona's parity rule leaves one free point, so i+j=3t-1.
    K = 3*t-1
    S = [1]  # S[i] = sum_{j=0}^i binom(t+2i,j)
    b = 1
    for i in range(K):
        m = t+2*i
        S.append(4*S[-1] + (t-1)*b//(i+1))
        b = b*(m+1)*(m+2)//((i+1)*(m+1-i))
    if t <= 6:
        assert all(x == sum(comb(t+2*i,j) for j in range(i+1))
                   for i,x in enumerate(S))
    B, i = max((2*S[i]*S[K-i], i) for i in range(K//2+1))
    return B, (t+2*i, t+2*(K-i), 1)

def scan(t):
    m = 3*t-1
    T = binom_row(m) + [0]
    for j in range(m-1,-1,-1):
        T[j] += T[j+1]
    W = binom_row(2*t)
    B, split = product_bound(t)
    best = (-1, None)
    ties = 0
    hits = []
    for d in range(1,(t+1)//2):
        N = 0
        for z in range(-t,t+1):
            c = max(-d,min(d,z))
            a, b = 2*t-c, 2*t+z-c
            N += W[t+z]*(T[a]*T[b-1] + T[a-1]*T[b])
        if N > best[0]:
            best = (N,d)
        ties += N == B
        if N > B:
            hits.append((t,d,N,B,split))
    return best, B, split, ties, hits

closest = (Fraction(0),)
tested = equal = 0
for t in range(3,201):
    (N,d), B, split, ties, hits = scan(t)
    tested += (t-1)//2
    equal += ties
    if hits:
        print("FIRST WIN:", hits[0], flush=True)
        break
    ratio = Fraction(N,B)
    if ratio > closest[0]:
        closest = (ratio,t,d,N,B,split)
    if t in (3,4,5,8,16,32,64,100,150,200):
        print("t, best d, floor(10^6 * best N/B):", t,d,10**6*N//B, flush=True)
else:
    print("Completed t=3..200; tested, equal, wins:", tested,equal,0)
print("Closest nonwinning ratio, t, d, N, B, (active blocks, free points):",closest)
```
