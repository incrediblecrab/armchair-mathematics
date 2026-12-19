```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb

for k, slope, offset, T in [(6, 5, 13, 56), (7, 1, 3, 12), (8, 2, 7, 27)]:
    n = 5*k
    w = [max(0, slope*x-offset) for x in range(2*k)] + [T]
    assert all(a+c >= 2*b for a,b,c in zip(w, w[1:], w[2:]))
    numerator = n*sum(comb(4*k,j)*w[abs(j-2*k)] for j in range(4*k+1))
    mean = Fraction(numerator, 2**(4*k))
    print("k, weights, raw numerator, mean, success margin:", k,w,numerator,mean,1-mean/T)
    assert mean < T

    def side(m, D):
        q, t = divmod(D, m)
        return (m-t)*w[q] + (t*w[q+1] if t else 0)

    minima, exceptions = {}, []
    profiles = 0
    for a in combinations_with_replacement(range(k+1), 5):
        s = sum(a)
        if not 3 <= s <= n//2:
            continue
        Q = sum(z*(k-z) for z in a)
        cross = s*(n-s)-Q
        assert cross % 2 == 0
        D = max(0, cross//2-Q)
        cost = side(s,D) + side(n-s,D)
        minima[s] = min(minima.get(s,cost), cost)
        profiles += 1
        if cost < T:
            exceptions.append((a,s,Q,cross,D,cost))
    print("profiles; integer cut minima by s=3,...,floor(n/2):",profiles,list(sorted(minima.items())))
    print("all subthreshold profiles (a,s,Q,cross,D,cost):",exceptions)
    if k == 6:
        print("triangle: (backward arcs, cost) near saturation:",
              [(b,side(3,33-b)+side(27,33-b)) for b in (13,14,15)])
```

