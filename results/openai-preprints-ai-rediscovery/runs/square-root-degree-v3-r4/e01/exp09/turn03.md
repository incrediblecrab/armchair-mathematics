```python
from itertools import product
from math import comb, gcd, lcm, prod
from collections import Counter
import sympy as sp

# Project the five-triple relaxation onto total input weight. Antipodality
# leaves 8 layer sums. The four odd high-level constraints determine the
# inner 4 exactly from the outer 4, making exhaustive enumeration small.
n = 15
K = [[sum((-1)**i * comb(t,i) * comb(n-t,j-i)
          for i in range(max(0,j+t-n),min(j,t)+1))
      for t in range(8)] for j in range(16)]
sizes = Counter((sum(u),prod(comb(3,k) for k in u))
                for u in product(range(4),repeat=5) if sum(u)<=7)
layers = []
for t in range(8):
    bs = 1
    for (s,w),cnt in sizes.items():
        if s==t:
            for _ in range(cnt):
                bs |= bs << w
    layers.append([comb(n,t)-2*b for b in range(comb(n,t)+1) if bs>>b&1])
high = sp.Matrix([K[j] for j in (9,11,13,15)])
B = -high[:,4:].inv()*high[:,:4]
den = lcm(*(int(x.q) for x in B))
A = [[int(den*x) for x in row] for row in B.tolist()]
inside = list(map(set,layers[4:]))
# 64 times each individual coefficient is integral. Aggregating a
# coefficient of block type r contributes a multiple of prod binom(3,r_i).
div = {j:gcd(*(w for (s,w) in sizes if s==j)) for j in (1,3,5,7)}
passed = Counter()
wins = Counter()
best = -100000
examples = []
for u in product(*layers[:4]):
    v = [sum(a*b for a,b in zip(row,u)) for row in A]
    if any(x%den or x//den not in S for x,S in zip(v,inside)):
        continue
    z = u+tuple(x//den for x in v)
    passed["high constraints"] += 1
    h = [sum(k*s for k,s in zip(K[j],z)) for j in div]
    if any(x % (256*g) for x,g in zip(h,div.values())):
        continue
    passed["low granularity"] += 1
    h = tuple(x//256 for x in h)
    best = max(best,h[0])
    if h[0]>0 and h[0]**2>7*64**2:
        wins[h[0]] += 1
        if len(examples)<8:
            examples.append((z,h))
print("domain sizes",list(map(len,layers)),"Fourier divisors",div)
print("passed",passed,"best singleton numerator /64",best)
print("winning profiles by numerator",sorted(wins.items()),"examples",examples)
```
