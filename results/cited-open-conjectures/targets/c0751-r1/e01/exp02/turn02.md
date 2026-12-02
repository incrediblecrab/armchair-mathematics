```python
from itertools import combinations
from math import isqrt
from collections import Counter

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def screen(p):
    A = sorted({i*i % p for i in range(p)})
    C = [[] for _ in range(p)]
    for i, j in combinations(A, 2):
        k = min(j-i, p-(j-i))
        C[(i+j) % p].append((k, i, j))
    classes = [sorted(c) for c in C if c]
    assert all(len(c) == (p+1)//8 for c in classes) and len(classes) == p-1
    assert all(c[0][0] < c[1][0] for c in classes)

    # In a chord class, the largest positive signed spatial slope must
    # occur at least twice. Within a chord it is (h_i+h_j)/L_k and
    # occurs just once. Thus this sum-slope is <= the largest sum-slope
    # of the other chords, even when it isn't the class maximum.
    # It suffices to enforce this for the shortest chord of each class.
    #
    # For L_k = 2 sin(pi*k/p), sin x <= x, sin x >= x-x^3/6,
    # and pi^2 < 10 give L_k/L_r <= 3*p^2*k / (r*(3*p^2-5*r^2)).
    scale = 10000
    t = 3*p*p
    den = [r*(t-5*r*r) for r in range(p//2+1)]
    H = dict.fromkeys(A, scale)  # upper bounds; normalize max h_i = scale
    trace = []
    for _ in range(40):
        G = H.copy()
        for (k,i,j), *others in classes:
            U = max((t*k*(H[v]+H[w])+den[r]-1)//den[r] for r,v,w in others)
            G[i] = min(G[i], U)
            G[j] = min(G[j], U)
        trace.append((sum(x == scale for x in G.values()), max(G.values())))
        if max(G.values()) < scale or G == H:
            break
        H = G
    return trace, sorted(i for i in A if G[i] == scale), G

primes = [p for p in range(47, 1600, 16) if prime(p)]
hist = Counter()
for p in primes:
    trace, survivors, G = screen(p)
    hist[len(trace) if not survivors else "unresolved"] += 1
    if p == 47:
        print("p=47 (remaining possible maxima, global upper bound) by round:", trace)
        print("p=47 last height bounds:", G)
    if survivors:
        print("unresolved:", p, "possible maxima:", survivors[:30], "total:", len(survivors))
print("primes tested:", primes)
print("histogram by first excluding round:", dict(hist))
```
