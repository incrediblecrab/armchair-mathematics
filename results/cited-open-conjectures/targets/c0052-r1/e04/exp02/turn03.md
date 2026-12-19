```python
from collections import Counter
from functools import cache
from math import comb
import sympy as S

# h=8 was the endpoint. Test h=9 separately in the open cell (8,infinity),
# using full forest series, without interpolation or degree truncation.
h = 9
A = [[Counter({v: 1})] for v in ((0, 0), (1, 0), (0, 1))]
for n in range(1, 2*h+1):
    for s, (l, r) in enumerate(((1, 2), (0, 2), (0, 1))):
        out = Counter()
        for j in range(n):
            for (a, b), v in A[l][j].items():
                for (c, d), w in A[r][n-1-j].items():
                    out[a+c, b+d] += v*w
        A[s].append(out)

@cache
def image(x, y, z, n):
    if n == 0:
        return {(y, z): 1}
    if not (x or y or z):
        return {}
    powers = [x, y, z]
    s = next(i for i, v in enumerate(powers) if v)
    powers[s] -= 1
    out = Counter()
    for j in range(n+1):
        for (a, b), v in A[s][j].items():
            for (c, d), w in image(*powers, n-j).items():
                out[a+c, b+d] += v*w
    return out

F, vertices = A[0][2*h], 2*h+1
for r in (3, 1, 4, 2):
    out = Counter()
    for (y, z), v in F.items():
        for key, w in image(vertices-y-z, y, z, r).items():
            out[key] += v*w
    F, vertices = out, vertices+r

C = Counter()
for (y, z), count in F.items():
    if (vertices-y-z)//2 == h-3:
        C[y//2] += count
assert set(C) == set(range(9))
row = tuple(C[j] for j in range(9))
assert row == row[::-1]
gamma = []
for j in range(5):
    gamma.append(row[j]-sum(gamma[k]*comb(8-2*k, j-k) for k in range(j)))
Q = tuple((-1)**j*v for j, v in enumerate(gamma))

def sturm(desc):
    t = S.Symbol("t")
    p = S.Poly.from_list(list(desc), t, domain=S.QQ).sqf_part()
    chain = p.sturm()
    def variations(vals):
        signs = [S.sign(v) for v in vals if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return p.degree(), tuple(variations(vals) for vals in (
        [q.LC()*(-1)**q.degree() for q in chain],
        [q.eval(0) for q in chain],
        [q.LC() for q in chain]))

print("h=9, i=6; ascending row:", row)
print("descending Q:", Q)
print("squarefree degree and Sturm variations (-inf,0,+inf):",
      "row", sturm(row[::-1]), "Q", sturm(Q))
```
