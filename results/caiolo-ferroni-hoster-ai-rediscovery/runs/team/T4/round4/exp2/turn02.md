```python
from collections import Counter
from functools import cache
from fractions import Fraction as Q
from math import comb

# Restriction types: (number of full K4 components, three-point lines, coloops).
def rk(X):
    k, t, p = X
    return 3*k + 2*t + p

@cache
def subflats(X):
    k, t, p = X
    h = Counter({(0,0,i): comb(p,i) for i in range(p+1)})
    graphic = {(1,0,0):1, (0,1,0):4, (0,0,2):3, (0,0,1):6, (0,0,0):1}
    line = {(0,1,0):1, (0,0,1):3, (0,0,0):1}
    for factor in [graphic]*k + [line]*t:
        h2 = Counter()
        for (i,j,l), n in h.items():
            for (a,b,c), m in factor.items():
                h2[i+a,j+b,l+c] += n*m
        h = h2
    return h

@cache
def flags(X, mask):
    if not mask:
        return 1
    r = mask.bit_length()
    rest = mask ^ (1 << (r-1))
    return sum(n*flags(Y,rest) for Y,n in subflats(X).items() if rk(Y)==r)

def gamma(f):
    h = f[:]
    for b in (1,2,4,8,16):
        for s in range(32):
            if s & b:
                h[s] -= h[s^b]
    return tuple(sum(h[31^s] for s in range(16)
                     if (s & (s<<1)) == 0 and s.bit_count()==k) for k in range(3))

N = (1,1,4)
base = gamma([flags(N,s) for s in range(32)])
delta = {}
cost = {}
for X,n in sorted(subflats(N).items()):
    if rk(X) not in (6,7):
        continue
    fs = {Y:v for Y,v in subflats(X).items() if rk(Y)==5}
    local = [flags(X,s) - sum(v*flags(Y,s) for Y,v in fs.items()) for s in range(16)]
    delta[X] = gamma([0]*16 + local)
    # F* is the unique flat comprising the K4 and the full U23 with no coloops.
    cost[X] = sum(fs.values()) + 14*fs.get((1,1,0),0)
    print("rank/type, count, #rank-5 flats, delta:", rk(X), X, n, sum(fs.values()), delta[X])
assert base == (316,9389,16954)
assert all(6*(-d[0]) <= 5*cost[X] and -d[2] <= 49*cost[X] for X,d in delta.items())
W = sum(n for Y,n in subflats(N).items() if rk(Y)==5) + 14
print("total endpoint budget, lower bounds a,c:", W, base[0]-Q(5,6)*W, base[2]-49*W)

def scaled(g,p,q):
    a,b,c = g
    return q*q*a + p*q*b + p*p*c

for p,q in [(-1,2),(-15,29)]:
    changes = {X:scaled(d,p,q) for X,d in delta.items()}
    active = {X:v for X,v in changes.items() if v>0}
    assert all(subflats(X).get((1,1,0),0)==1 for X in active)
    price = max([0]+list(active.values()))
    print("cut",Q(p,q),"scaled base",scaled(base,p,q),"max scaled delta",max(changes.values()),
          "positive types",active,"exact LP max G(u)",Q(scaled(base,p,q)+price,q*q))
```
