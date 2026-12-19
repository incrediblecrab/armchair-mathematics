```python
from collections import Counter, deque
from fractions import Fraction
from functools import reduce
from itertools import combinations
from operator import xor
import sympy as sp

for t in (0, 1, 2):
    m = 2*t + 1
    n, r = 2**m - 1, 2**t
    L = 2*r - 1
    # Delete coordinate 0. Parity-check rows are the punctured monomials
    # of degree <= t, since RM(t,2t+1) is self-dual.
    mons = [s for s in range(1 << m) if s.bit_count() <= t]
    g = [0] + [sum(1 << j for j,s in enumerate(mons) if x&s == s)
               for x in range(1, n+1)]
    assert len(set(g)) == n+1
    N = 1 << len(mons)
    dist = [-1]*N
    dist[0] = 0
    q = deque([0])
    gens = g[1:]
    while q:
        v = q.popleft()
        for h in gens:
            z = v ^ h
            if dist[z] == -1:
                dist[z] = dist[v]+1
                q.append(z)
    assert min(dist) == 0
    d = max(dist)
    def profile(v):
        counts = Counter(dist[v^h]-dist[v] for h in gens)
        return tuple(counts[i] for i in (-1,0,1))
    profiles = [set() for _ in range(d+1)]
    for v,i in enumerate(dist):
        profiles[i].add(profile(v))
    dr = all(len(s) == 1 for s in profiles)
    print(f"t={t} n={n} vertices={N} d={d} DR={dr} layers={sorted(Counter(dist).items())}")

    words = [0]
    for s in mons:
        row = sum(1 << (x-1) for x in range(1,n+1) if x&s == s)
        words += [w^row for w in words]
    wmin = min(w.bit_count() for w in words[1:])
    chars = [j for j,w in enumerate(words) if w.bit_count() == wmin]
    theta = n-2*wmin
    def deficit(v):  # (1 - normalized theta_1 projector entry)/2
        return Fraction(sum((j&v).bit_count()%2 for j in chars), len(chars))
    p = Fraction(wmin,n)
    ones = reduce(xor,gens)
    assert wmin == dist[ones] == L
    print("  theta1, multiplicity:",theta,len(chars))
    for k in range(min(n,2)+1):
        outcomes = set()
        for xs in combinations(range(1,n+1),k):
            v = reduce(xor,(g[x] for x in xs),ones)
            f = deficit(v)
            outcomes.add((dist[v], f, dist[v]**2*p/f if f else None))
        print("  deleted from ones:",k,"(distance, deficit, pointwise score):",outcomes)
    if dr:
        scores = {i: i*i*p/deficit(dist.index(i)) for i in range(d//2+1,d+1)}
        print("  intersection triples:",[next(iter(s)) for s in profiles],"eligible scores:",scores)
    if t >= 2:
        for E in (range(1,r+1), range(r,2*r)):
            v = reduce(xor,(g[x] for x in E),0)
            print("  support, distance, (c,a,b):",tuple(E),dist[v],profile(v))
        print("  all profiles at radius r:",sorted(profiles[r]))

L = sp.symbols("L", positive=True)
n = (L**2+2*L-1)/2
p = L/n
p2 = 2*n*p*(1-p)/(n-1)
q = (p2-p)/(1-p)
print("p2, (p2-p)/(1-p):",sp.factor(p2),sp.factor(q))
print("threshold minus statistic for L-2 vs L:",sp.factor(4*(L-1)/L**2-p2))
print("threshold minus statistic for L-2 vs L-1:",sp.factor((2*L-3)/(L-1)**2-q))
```
