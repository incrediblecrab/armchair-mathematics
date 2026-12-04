```python
from itertools import product, combinations
from math import comb
from collections import Counter

def layer(n, t, cap):
    return [p for p in product(range(min(t, cap) + 1), repeat=n) if sum(p) == t]

def successors(p, cap):
    return {p[:i] + (v + 1,) + p[i+1:] for i, v in enumerate(p) if v < cap}

# Ternary (3,3,3) box: minimum quadratic upper shadows, including zero.
q = layer(3, 2, 2)
b = [min(len(set().union(*(successors(p, 2) for p in U)))
         for U in combinations(q, j)) for j in range(len(q) + 1)]
print("ternary quadratic shadow minima:", b)

# Split branch. The three successive traces are in degrees 3, 2, 1.
# g3 uses socle-six duality; g2 uses the quadratic shadow directly.
g3 = [max(j for j, v in enumerate(b) if v <= a) for a in range(8)]
g2 = [7 - b[6-a] for a in range(7)]
g1 = [comb(a + 1, 2) for a in range(4)]
split = {}
for a, c, e in product(range(8), range(7), range(4)):
    if a + c + e == 10:
        split[a, c, e] = g3[a] + min(a, g2[c]) + min(c, g1[e])
M = max(split.values())
print("split h4 cap:", M, "rank floor:", 35-M,
      "maximizing traces:", [t for t, v in split.items() if v == M])

# Nonsplit branch under the trial rank bound 26.
for k in (1, 2, 3):
    ds = [d for d, v in enumerate(b) if v <= k]
    print("k, possible delta, caps on dim(V+S1U):",
          k, ds, [26-(15-d) for d in ds])

def shadow_linear(a):
    # Number of four-variable quadrics divisible by one of a coordinate variables.
    return 10 - comb(5-a, 2)

for s in (6, 7, 8):
    by_projection = {a: shadow_linear(a) + shadow_linear(s-a) - 1
                     for a in range(5) if 0 <= s-a <= 4}
    e = 8-s
    # h3=e in D/ann(E). For h2=1,2 strict growth forces h3<h2;
    # if h2=0 then h3=0. Only these small h2 need to be ruled out.
    h2_floor = next(h for h in range(4)
                    if h >= 3 or (e == 0 if h == 0 else e < h))
    print("s, projection floors after Koszul, E floor, total floor:",
          s, by_projection, h2_floor, min(by_projection.values()) + 8 + h2_floor)

# Independent sharpness check: all monomial basepoint-free ten-spaces.
# Each contains the four pure cubes, leaving six cubics in the box.
mixed = sorted(layer(4, 3, 2), reverse=True)
sh = {p: successors(p, 2) for p in mixed}
ranks = Counter()
for E in combinations(mixed, 6):
    rank = 16 + len(set().union(*(sh[p] for p in E)))
    ranks[rank] += 1
print("monomial rank histogram:", sorted(ranks.items()))
print("lex witness mixed exponents:", mixed[:6],
      "rank:", 16 + len(set().union(*(sh[p] for p in mixed[:6]))))

omega = sorted((p for p in layer(5, 3, 3) if 3 not in p[1:4]), reverse=True)
w = omega[10-(4-1)-1]
print("omega'_7, H'_7:", w, sum(a*3**(3-i) for i, a in enumerate(w[:4])))
# On x0=1, the five multiples of x1(x1-x0) and the three grid cubics
# give {0,1} x {0,1,2}^3. Impose x1*x2*(x2-1) and x1*x2*x3.
pts = [(x,y,z,t) for x,y,z,t in product(range(2), range(3), range(3), range(3))
       if x*y*(y-1) == 0 and x*y*z == 0]
print("attaining grid counts by x1:", sorted(Counter(p[0] for p in pts).items()),
      "total:", len(pts))
```
