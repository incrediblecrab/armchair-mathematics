```python
from itertools import product
from math import comb, gcd

n = 8198
center = n // 2
last_zero = n - 4111
assert last_zero == 4087

# H(k)=0 forces both Boolean entries to vanish, regardless of orientation.
# In each order-8196 stride, identify every term not already known to vanish.
for h in range(3):
    live = [(h + 683*i, (-1)**i * comb(12, i) % 683)
            for i in range(13)
            if min(h + 683*i, n - h - 683*i) > last_zero]
    print("stride shift", h, "remaining (weight, coefficient mod 683):", live)
    assert live == [(4098+h, 241)]

K = tuple(range(last_zero+1, 4098))
assert len(K) == 10
a = tuple((-1)**k * comb(n, k) for k in K)
b = tuple(w * (n-2*k)**2 for k, w in zip(K, a))
scale = gcd(*a)
A = tuple(w//scale for w in a)
B = tuple(w//scale for w in b)
print("remaining left weights:", K)
print("signed M0 coefficients after division by their positive gcd:", A)

def half(start, end):
    return [(v, sum(t*w for t,w in zip(v,A[start:end])),
                sum(t*w for t,w in zip(v,B[start:end])))
            for v in product(range(3), repeat=end-start)]

L, R = half(0,5), half(5,10)
tested = m0 = m2 = joint_mod = 0
survivors = []
for u,x,y in L:
    for v,z,w in R:
        tested += 1
        joint_mod += ((x+z) % 1000003 == 0)
        if x+z == 0:
            m0 += 1
            if y+w == 0:
                m2 += 1
                survivors.append(u+v)
print("tested, scaled M0 zero mod 1000003, exact M0 zero, exact M0=M2=0:",
      tested, joint_mod, m0, m2)
assert tested == 3**10
print("exact even-moment survivors:", survivors)

oriented = 0
for H in survivors:
    singles = [k for k,t in zip(K,H) if t==1]
    doubles = [j for k,t in zip(K,H) if t==2 for j in (k,n-k)]
    for sides in product(range(2),repeat=len(singles)):
        support = sorted(doubles + [n-k if s else k for k,s in zip(singles,sides)])
        def moment(r):
            return sum((-1)**k*comb(n,k)*(n-2*k)**r for k in support)
        if moment(1) or moment(3):
            continue
        oriented += 1
        if not support:
            print("normalized zero profile; moments:", tuple(moment(r) for r in range(4)))
            continue
        def diff(j):
            return sum((-1)**(j-k)*comb(j,k) for k in support if k<=j)
        degree = next(j for j in range(n,-1,-1) if diff(j))
        print("COUNTEREXAMPLE support:", support)
        print("degree:", degree, "exact forward differences at 0 from degree through n:",
              [diff(j) for j in range(degree,n+1)])
print("normalized Boolean profiles passing all four exact moments:", oriented)
```
