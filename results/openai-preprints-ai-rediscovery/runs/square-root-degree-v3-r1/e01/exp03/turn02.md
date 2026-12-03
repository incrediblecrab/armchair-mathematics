```python
from math import comb
from itertools import product
from fractions import Fraction
from collections import Counter

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def coord_profiles(n,H):
    # q[k] counts negative k-subsets *avoiding* the distinguished coordinate.
    # The normalized q[k]/C(n-1,k) agrees with a degree <= 5 polynomial in k.
    m = n-1
    def weights(k):
        return [(-1)**(5-t)*C(m-t,k-t)*C(k-t-1,5-t) for t in range(6)]
    profiles = []
    for q1,q2,q3,q4 in product(range(H[1]-1,H[1]+1), range(H[2]+1),
                                 range(H[3]+1),range(H[4]+1)):
        lo = [H[0],q1,q2,q3,q4]
        w = weights(m)
        # Oddness: H[1] = q[1] + 1 - q[m].
        num = q1+1-H[1]-sum(x*y for x,y in zip(lo,w))
        if num % w[5]:
            continue
        q5 = num//w[5]
        if not (0 <= q5 <= H[5]):
            continue
        lo.append(q5)
        q = lo+[sum(x*y for x,y in zip(lo,weights(k))) for k in range(6,m+1)]
        if any(not (0 <= z <= C(m,k)) for k,z in enumerate(q)):
            continue
        if any(H[k] != q[k]+C(m,k-1)-q[n-k] for k in range(1,len(H))):
            continue
        profiles.append(tuple(q))
    return profiles

for n,H in [(12,[0,3,9,1,9,162,462]),(13,[0,3,12,10,10,171,624])]:
    Q=coord_profiles(n,H)
    def coeff(q):
        return 1-Fraction(2*sum(q),2**(n-1))
    print("n =", n, "number of coordinate profiles:",len(Q))
    for neg in [True,False]:
        T=[q for q in Q if (q[1] < H[1]) == neg]
        print("negative singleton?",neg,"possible Fourier coefficients:", sorted(Counter(map(coeff,T)).items()))
        if len(T) <= 25:
            print("  possibilities (incidences at layers 2..5; Fourier coefficient):",
                  [(tuple(H[j]-q[j] for j in range(2,6)), str(coeff(q))) for q in T])
```

