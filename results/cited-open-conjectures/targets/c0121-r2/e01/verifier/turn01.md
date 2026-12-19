```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd

T = [(0,2),(2,4),(0,4),(0,5),(5,7),(7,9),(5,9)]
S = [(1,3),(3,6),(6,8),(1,8),(1,6),(3,5),(0,8)]
boundary = {(i,i+1) for i in range(9)} | {(0,9)}
zero = (0,)*7

def edge(i,j):
    return min(i,j), max(i,j)

def cross(x,y):
    i,j = x
    u,v = y
    return i < u < j < v or u < i < v < j

def seed(T):
    assert len(set(T)) == len(T) == 7
    assert all(0 <= i < j <= 9 and (i,j) not in boundary for i,j in T)
    assert not any(cross(x,y) for x,y in combinations(T,2))
    E = dict.fromkeys(boundary, zero)
    for k,x in enumerate(T):
        E[x] = tuple(int(i == k) for i in range(7))
    return E

def diagonal(E,r,s):
    @cache
    def p(k):
        x = edge(r,k)
        if x in E:
            return {E[x]: 1}
        # Take the last triangle traversed by (r,k), with opposite side (u,v).
        for (u,v),den in E.items():
            uk, vk = edge(u,k), edge(v,k)
            if cross(x,(u,v)) and uk in E and vk in E:
                ans = Counter()
                for endpoint,side in [(u,E[vk]), (v,E[uk])]:
                    for t,w in p(endpoint).items():
                        ans[tuple(a+b-c for a,b,c in zip(t,side,den))] += w
                print(f"Ptolemy: p{r}{k} across p{u}{v}")
                return ans
        raise AssertionError(("missing triangle",r,k))
    return p(s)

good = seed(S)
g18, g36 = diagonal(good,1,8), diagonal(good,3,6)
assert list(g18.values()) == list(g36.values()) == [1]
print("Comparison seed, sole exponent:",
      tuple(19*i+j for i,j in zip(next(iter(g18)),next(iter(g36)))))

bad = seed(T)
p18, p36 = diagonal(bad,1,8), diagonal(bad,3,6)
print("p18 Laurent terms:", sorted(p18.items()))
print("p36 Laurent terms:", sorted(p36.items()))

# Convolve the actual Laurent terms. Discard a partial exponent only if
# some fixed coordinate cannot reach its target with the remaining factors.
factors = [p36] + [p18]*19
target = (-11,8,-9,None,4,-19,3)
fixed = [j for j,x in enumerate(target) if x is not None]
N = len(factors)
lo, hi = [zero]*(N+1), [zero]*(N+1)
for k in reversed(range(N)):
    lo[k] = tuple(lo[k+1][j]+min(t[j] for t in factors[k]) for j in range(7))
    hi[k] = tuple(hi[k+1][j]+max(t[j] for t in factors[k]) for j in range(7))

layer = {zero: 1}
for k,P in enumerate(factors,1):
    nxt = Counter()
    for t,w in layer.items():
        for u,v in P.items():
            h = tuple(i+j for i,j in zip(t,u))
            if all(h[j]+lo[k][j] <= target[j] <= h[j]+hi[k][j] for j in fixed):
                nxt[h] += w*v
    layer = nxt

A = Counter()
for t,w in layer.items():
    assert all(t[j] == target[j] for j in fixed)
    A[t[3]] += w
print("Entire nonzero slice:", sorted(A.items()))
print("Common factor:", gcd(*A.values()))
print("Log-concavity determinant at -8:", A[-8]**2 - A[-9]*A[-7])
print("Strict valley:", A[-9] > A[-8] < A[-7])
```
