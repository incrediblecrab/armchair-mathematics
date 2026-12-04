```python
from fractions import Fraction as Q
from collections import defaultdict

def certificate(n):
    primal, load = {}, defaultdict(Q)
    dual = Q(0)
    for d in range(n):
        low = 2*d < n
        for p in (0, 1):
            N = n - 1 - p
            h = N // 2
            for i in range(d - p + 1):
                j = d - p - i
                C = ("C", i, j, p)
                primal[C] = (Q(1, 2), low)
                for k in range(n - d):
                    l = n - 1 - d - k
                    assert min(i,j,k,l) >= 0 and i+j+k+l == N
                    y = Q(1 + int(max(i,j,k,l) <= h), 4*(h+1))
                    dual += y
                    X, U, V = ("X",d,k), ("U",i,k), ("V",j,k)
                    primal[X] = (1, not low)
                    primal[U] = primal[V] = (1, False)
                    assert any(primal[F][1] for F in (C,X,U,V))
                    for F in (C,X,U,V):
                        load[F] += y
    # Deliberately discount both tilt costs to 1 from 2/sqrt(3).
    for F, (cap, bought) in primal.items():
        assert load[F] <= cap
        if bought:
            assert load[F] == cap
    cost = sum(cap for cap, bought in primal.values() if bought)
    assert cost == dual == Q(n*(n+1),4)
    return 4*dual/n**2

for n in [1,2,3,4,5,7,8,11,12,16,24,31,32,49]:
    print(n, certificate(n))
```
