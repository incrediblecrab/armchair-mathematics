```python
from math import gcd
from collections import Counter

# Parallel slopes can all be sheared to 0. Translate the even-even puncture
# to 0; the (x parity, height) pairs are then (0,0),(1,B),(0,C),(1,E).
# Test all admissible horizontal punctures at once, not just x in {0,1}.
def parallel(m):
    n = 2*m
    K = []
    min_width = 10**9
    for a in range(m):
        for b in range(a % 2, m, 2):
            for c in range(a % 2, m, 2):
                e = n-a-b-c
                if not 0 <= e < m or e % 2 != a % 2:
                    continue
                # Length, horizontal parity, and vertical parity force the
                # four counts to have the same parity. The t-sum interval
                # has this many consecutive integers before reduction mod m.
                w = 1 + sum(k*(m-1-k) for k in (a,b,c,e))
                min_width = min(min_width,w)
                assert w >= m
                K.append((b,c,e))
    # For each B,C and count vector, delete precisely the E for which
    # b*B+c*C+e*E == 0 mod n: the horizontal sum can always be cancelled.
    K.sort(key=lambda t: (gcd(n,t[2]), -min(t)))
    masks = [[0]*n for _ in range(m)]
    for e in range(m):
        for j,E in enumerate(range(1,n,2)):
            masks[e][e*E % n] |= 1 << j
    kinds = Counter()
    unexpected = []
    missed = []
    forms = [(0,1),(m,1)] + ([(m,2)] if m%2 else [])
    for B in range(0,n,2):
        for C in range(1,n,2):
            left = (1<<m)-1
            for b,c,e in K:
                left &= ~masks[e][(-b*B-c*C) % n]
                if not left:
                    break
            for j,E in enumerate(range(1,n,2)):
                # Does f(x,y)=alpha*x+beta*y send the full strands to
                # two primitive rows whose heights differ by a generator?
                found = []
                for alpha,beta in forms:
                    z = sorted((0,(alpha+beta*B)%n,beta*C%n,(alpha+beta*E)%n))
                    if z[1]==0 and z[2]==z[3] and gcd(z[2],n)==1:
                        found.append((alpha,beta))
                if (left>>j)&1:
                    if found:
                        kinds[tuple(found)] += 1
                    else:
                        unexpected.append((B,C,E))
                elif found:
                    missed.append((B,C,E))
    print("m =",m,"height triples =",m**3,"minimum interval width =",min_width,
          "surviving triples by row form =",dict(kinds),
          "unclassified survivors =",len(unexpected),unexpected[:5],
          "row-form triples rejected =",len(missed),missed[:5],flush=True)

for m in (4,6,8,9,10,12,14,15,16,18,20,21,24,25,27,30,32):
    parallel(m)
```
