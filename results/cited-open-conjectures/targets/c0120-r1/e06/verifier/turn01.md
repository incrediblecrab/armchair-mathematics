```python
from collections import Counter
from itertools import combinations
from operator import add, sub

initial = ((0,4),(1,3),(1,4),(6,8),(0,6),(0,8),(0,5))
common = ((0,2),(2,9),(3,9),(3,7),(3,5),(5,7),(7,9))
boundary = {(i,i+1) for i in range(9)} | {(0,9)}

def crosses(u, v):
    i,j = u
    k,l = v
    return i < k < j < l or k < i < l < j

for T in (initial, common):
    assert len(set(T)) == 7
    assert all(0 <= i < j <= 9 and (i,j) not in boundary for i,j in T)
    assert not any(crosses(u,v) for u,v in combinations(T,2))
assert {(2,9),(3,7)} <= set(common)

# Sparse Laurent polynomials indexed by (a,b,c,d,e,f,z) exponents.
zero = (0,)*7
known = {edge: Counter({zero: 1}) for edge in boundary}
units = {edge: tuple(int(j == i) for j in range(7))
         for i,edge in enumerate(initial)}
known.update({edge: Counter({u: 1}) for edge,u in units.items()})

def mul(P,Q):
    R = Counter()
    for u,m in P.items():
        for v,n in Q.items():
            R[tuple(map(add,u,v))] += m*n
    return R

def chord(i,j):
    i,j = sorted((i,j))
    if (i,j) not in known:
        k,l = next(edge for edge in initial if crosses((i,j),edge))
        num = (mul(chord(i,k),chord(j,l)) +
               mul(chord(i,l),chord(j,k)))
        known[i,j] = Counter({tuple(map(sub,u,units[k,l])): m
                              for u,m in num.items()})
    return known[i,j]

for i,j,k,l in combinations(range(10),4):
    assert mul(chord(i,k),chord(j,l)) == (
        mul(chord(i,j),chord(k,l)) + mul(chord(i,l),chord(j,k)))

P, Q = chord(2,9), chord(3,7)
target = (-6,7,-8,-14,13,0)
lo = tuple(min(v[i] for v in Q) for i in range(6))
hi = tuple(max(v[i] for v in Q) for i in range(6))

# Discard a partial product only if the remaining copies of Q cannot
# reach a fixed exponent. Never restrict the free z exponent.
def reachable(u, remaining):
    return all(u[i] + remaining*lo[i] <= t <= u[i] + remaining*hi[i]
               for i,t in enumerate(target))

D = {u:m for u,m in P.items() if reachable(u,14)}
for remaining in reversed(range(14)):
    R = Counter()
    for u,m in D.items():
        for v,n in Q.items():
            w = tuple(map(add,u,v))
            if reachable(w,remaining):
                R[w] += m*n
    D = R

assert all(w[:6] == target for w in D)
s = Counter({w[6]: n for w,n in D.items()})
print("factor support sizes:", len(P), len(Q))
print("full slice:", sorted(s.items()))
print("defect at -8:", s[-8]**2 - s[-9]*s[-7])
```
