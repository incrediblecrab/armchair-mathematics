```python
from collections import Counter, deque
from itertools import combinations
from fractions import Fraction
from math import comb
import sympy as S

# Independent small-n check on actual vertices. Translation makes it
# sufficient to check every vertex's layer-neighbor counts about 0.
small = Counter()
for n in range(2, 12):
    V = range(1 << n)
    spheres = [[x for x in V if x.bit_count() == w] for w in range(n+1)]
    for a, b in combinations(range(1, n+1), 2):
        small["pairs"] += 1
        moves = spheres[a] + spheres[b]
        dist = [-1]*len(V)
        dist[0] = 0
        queue = deque([0])
        while queue:
            x = queue.popleft()
            for g in moves:
                y = x ^ g
                if dist[y] == -1:
                    dist[y] = dist[x]+1
                    queue.append(y)
        if -1 in dist or max(dist) < 5:
            continue
        d = max(dist)
        layers = [[x for x in V if dist[x] == i] for i in range(d+1)]
        def row(x):
            return Counter(dist[x ^ g] for g in moves)
        if any(any(row(x) != ref for x in group[1:])
               for group in layers for ref in [row(group[0])]):
            continue
        def charsum(group, s):
            mask = (1 << s)-1
            return sum(1-2*((x & mask).bit_count() % 2) for x in group)
        eig = [charsum(moves, s) for s in range(1, n+1)]
        s = 1 + eig.index(max(eig))
        u = [Fraction(charsum(group, s), len(group)) for group in layers]
        scores = [i*i*(1-u[1])/(1-u[i]) for i in range(1,d+1)]
        if (a,b) == (1,2) or (n%2 == 0 and (a,b) == (2,n-1)):
            assert scores == list(range(1,d+1))
            small["halved models"] += 1
        else:
            assert (a,b) == (1,n) or (n%2 == 0 and (a,b) == (n-1,n))
            assert scores == [Fraction(n*i,n+1-i) for i in range(1,d+1)]
            small["folded models"] += 1
        assert scores[-1] > max(scores[:-1])
print("Explicit-vertex check, 2 <= n <= 11:", dict(small))

# General strict bound for single-weight N_(2l+2)/N_(2l), when N_(2l)>0,
# using (w-l)(n-w-l) <= (n-2l)^2/4.
n, l = S.symbols("n l", integer=True, positive=True)
upper = (2*l+1)*(n-2*l)/(2*(l+1)*(n-2*l-1))
print("1 - ratio upper bound =", S.factor(1-upper))

# Complementary generators: use h=2w, not h=2 for w=2, so both
# comparison weights really are in layer 2.
for w in (1,2):
    margin = 2*S.binomial(n,w) - 2*comb(2*w,w)
    print("{w,n-w}, w =", w, "N_n - N_(2w) =", S.factor(S.expand_func(margin)))

def two(n,a,b,h):
    total = 0
    for p in (a,b):
        for q in (a,b):
            z, odd = divmod(h+p-q, 2)
            if not odd and 0 <= z <= h and 0 <= p-z <= n-h:
                total += comb(h,z)*comb(n-h,p-z)
    return total

for n in range(12,129):
    for w in (1,2):
        assert {n,2*w}.isdisjoint({w,n-w})
        assert (two(n,w,n-w,n),two(n,w,n-w,2*w)) == (
            2*comb(n,w), 2*comb(2*w,w))
    if n%2 == 0:
        continue
    assert (two(n,2,n,4),two(n,2,n,n-2)) == (6,2)

    # For {n-1,n}, after j steps the displacement is (j mod 2)*1
    # plus at most j unit vectors; any weight <=j can be so added.
    r = n//2
    def distance(h):
        return min(h+h%2, n-h+(1-(n-h)%2))
    def same_layer(h):
        return sum(mult for t,mult in [(n-h,1),(n-h-1,n-h),(n-h+1,h)]
                   if mult and distance(t) == distance(h))
    h1,h2 = (r,r-1) if r%2 == 0 else (r+1,r+2)
    assert (distance(h1),distance(h2)) == (r,r)
    assert (same_layer(h1),same_layer(h2)) == (r+1,0)
print("Odd {n-1,n}, n=2r+1: same-layer row counts r+1 versus 0 in layer r.")
```
