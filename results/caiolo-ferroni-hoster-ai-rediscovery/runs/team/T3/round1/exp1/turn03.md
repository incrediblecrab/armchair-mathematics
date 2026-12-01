```python
from math import comb
from fractions import Fraction
from itertools import permutations
from collections import Counter

def uniform_gamma(r, n):
    d = r - 1
    if n == d:
        return (0, 0, 0)  # polynomial extension, not a rank-r matroid
    H = [comb(n-1, d)] + [0]*d
    for j in range(r-1):
        eulerian = Counter(sum(a > b for a,b in zip(p,p[1:]))
                           for p in permutations(range(j)))
        weight = comb(n,j)*comb(n-j-1,d-j)
        for k, count in eulerian.items():
            for i in range(1, r-j):
                H[k+i] += weight*count
    a = H[0]
    b = H[1]-d*a
    c = H[2]-comb(d,2)*a-(d-2)*b
    g = (a,b,c)
    assert H == [sum(v*comb(d-2*i,j-i) for i,v in enumerate(g) if i<=j<=d-i)
                 for j in range(r)]
    return g

for r in (5,6):
    d = r-1
    samples = [uniform_gamma(r,d+s) for s in range(d+1)]
    samples = [(*g,4*g[1]-16*g[0]-g[2]) for g in samples]
    for name, values in zip(("a","b","c","Q"),zip(*samples)):
        # P(d+s) = sum_j w_j C(d,j) C(s,j) by Newton interpolation.
        diffs = list(values)
        w = []
        while diffs:
            w.append(Fraction(diffs[0],comb(d,len(w))))
            diffs = [b-a for a,b in zip(diffs,diffs[1:])]
        print(r, name, "w =", ", ".join(map(str,w)),
              "nondecreasing =", all(a<=b for a,b in zip(w,w[1:])))
        for s in range(1, 2*d+3):
            g = uniform_gamma(r,d+s)
            v = dict(zip(("a","b","c","Q"),(*g,4*g[1]-16*g[0]-g[2])))[name]
            assert v == sum(w[j]*comb(d,j)*comb(s,j) for j in range(d+1))
```
