```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, gcd, prod
from sympy import prevprime

R = 160

# If even the smallest mass exceeds 2/3 of the largest, three masses
# cannot equal two. Each factor in the endpoint/center ratio increases
# with m, so one strict inequality certifies the entire infinite tail.
def tail_margin(t):
    m = 2*t*t
    assert m >= R
    return 3*prod(m-j for j in range(R)) - 2*prod(m+j+1 for j in range(R))

T = next(t for t in range(9, 1000) if tail_margin(t) > 0)
assert tail_margin(T-1) <= 0
print("first t with 3*C(n,m-160) > 2*C(n,m):", T, flush=True)

def scan(t):
    n, m = 4*t*t, 2*t*t
    L = min(R, m)
    # Exact common scaling of C(n,m+x); no large factorials needed.
    W = [prod(m+i for i in range(1, L+1))]
    for i in range(L):
        b, rem = divmod(W[-1]*(m-i), m+i+1)
        assert not rem
        W.append(b)
    g = gcd(*W)
    W = [w//g for w in W]
    ct = Counter()
    for r in range(2, L+1):
        a = -r  # Reflect so the leftmost support point has maximum radius.
        if 3*W[r] > 2*W[0]:
            continue
        ct["anchors"] += 1
        # The reduced numerator of W[|x|]/W[r] must divide a product
        # of three distances from a, each at most 2r.
        ok = [W[i]//gcd(W[i], W[r]) <= (2*r)**3 for i in range(r+1)]
        sites = [x for x in range(a+1, r+1) if ok[abs(x)]]
        same = [x for x in sites if (x-a) % 2 == 0]
        opp = [x for x in sites if (x-a) % 2 == 1]
        pairs = defaultdict(list)
        for u, v in combinations(opp, 2):
            pairs[W[abs(u)]+W[abs(v)]].append((u, v))
        for b, c in combinations(same, 2):
            ct["triples"] += 1
            for u, v in pairs.get(W[r]+W[abs(b)]+W[abs(c)], ()):
                if not a < u < b < v < c:
                    continue
                X = (a, u, b, v, c)
                ct["M0"] += 1
                for j in range(1, 4):
                    if sum((-1)**i * W[abs(x)] * x**j for i, x in enumerate(X)):
                        break
                    ct["M0_through_"+str(j)] += 1
                else:
                    K = tuple(m+x for x in X)
                    M = tuple(sum((-1)**k*comb(n,k)*(n-2*k)**j for k in K)
                              for j in range(4))
                    assert M == (0, 0, 0, 0)
                    print("CERTIFICATE:", n, K, M, flush=True)
    return ct

keys = ("prime_excluded", "searched_t", "anchors", "triples", "M0",
        "M0_through_1", "M0_through_2", "M0_through_3")
for start, stop in ((1, 45), (46, 63), (64, T-1)):
    total = Counter()
    for t in range(start, stop+1):
        n = 4*t*t
        if prevprime(n+2) > n-3:
            total["prime_excluded"] += 1
            continue
        total["searched_t"] += 1
        total.update(scan(t))
    print("inclusive t range", (start, stop), {k: total[k] for k in keys}, flush=True)
```
