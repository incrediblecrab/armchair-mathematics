```python
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb

def stable_coefficient(drops, s, q):
    # Weyl extraction for the row-repeated triple at pt >= sq, s=pm.
    # Each positive root contributes exponent +1, 0, or -1 to the
    # product of the two equal-part Weyl denominators divided by the full one.
    a = [sum(d >= i for d in drops) for i in range(1, 6) for _ in range(q)]
    b = [v for v in (2,1,1,1,0) for _ in range(q)]
    supply = [s]*q + [0]*(3*q) + [-s]*q
    n, radix = len(a), s*q+1
    states = {0: 1}
    for i, d in enumerate(supply):
        edges = []
        for j in range(i+1, n):
            exp = int(a[i] == a[j]) + int(b[i] == b[j]) - 1
            if exp:
                edges.append((radix**(j-i-1), exp))
        @cache
        def shifts(h, left):
            if h == len(edges):
                return [(0, 1)] if left == 0 else []
            place, exp = edges[h]
            ans = []
            for v in range(1 + (min(1,left) if exp == 1 else left)):
                sign = -1 if exp == 1 and v else 1
                ans.extend((tail+v*place, sign*w) for tail,w in shifts(h+1,left-v))
            return ans
        nxt = defaultdict(int)
        for encoded, w in states.items():
            tail, incoming = divmod(encoded, radix)
            if d + incoming >= 0:
                for inc, sign in shifts(0, d+incoming):
                    nxt[tail+inc] += sign*w
        states = {z:w for z,w in nxt.items() if w}
        shifts.cache_clear()
    assert set(states) <= {0}
    return states.get(0,0)

for k, s, qs in [(3,1,range(1,6)), (2,2,range(1,4))]:
    for drops in combinations(range(1,5),k):
        vals = [stable_coefficient(drops,s,q) for q in qs]
        # Lower bound from distinct q-fold sums of the three minimal tableaux.
        lower = [comb(q+2,2) for q in qs]
        print("stable Weyl coefficients",drops,"s",s,":",vals,"lower",lower,flush=True)
        assert vals == lower

for s in range(1,6):
    vals = [stable_coefficient((2,4),s,q) for q in (1,2)]
    print("paired stable, p",s,"q=1,2:",vals,flush=True)
    assert vals == [comb(s+q,s) for q in (1,2)]
```
