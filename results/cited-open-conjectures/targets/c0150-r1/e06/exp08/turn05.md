```python
from itertools import product

# Each of the d+1 matched arm pairs costs at least 1. Track exact
# coefficients at excess 0,1,2 above that bound, conditional on hub color.
pairs = [(a, b, a+b-1) for a in range(4) for b in range(4)
         if a != b and a+b <= 3]
zero = (1, 0, 0)
tip = tuple(tuple(sum(a != h and e == j for a, b, e in pairs)
                  for j in range(3)) for h in range(4))

def prepend(bit, tail):
    out = []
    for h in range(4):
        row = [0, 0, 0]
        for a, b, e in pairs:
            if a != h:
                v = tail[b if bit else a]
                for j in range(3-e):
                    row[j+e] += v[j]
        out.append(tuple(row))
    return tuple(out)

def mul(x, y):
    a, b, c = x
    u, v, w = y
    return (a*u, a*v+b*u, a*w+b*v+c*u)

arms = [(0, tip)]
for d in range(1, 13):
    arms = [(s ^ bit, prepend(bit, t)) for s, t in arms for bit in (0, 1)]
    prod = [[zero for _ in range(4)] for _ in range(2)]
    for s, t in arms:
        for h in range(4):
            prod[s][h] = mul(prod[s][h], t[h])
    k = 2**(d-1)
    M = (d+1)*k

    def bare(s):
        return tuple(sum(prod[s][h][j-h] for h in range(j+1)) for j in range(3))

    def matched(s):
        return tuple(sum(prod[s][a][j-e] for a, b, e in pairs if e <= j)
                     for j in range(3))

    def extra_leaves(s, r):
        # Absolute weight M+2, for r>=2: hub 1 or 2, or hub 0 when r=2.
        return prod[s][1][1] + prod[s][2][0] + (r == 2)*prod[s][0][0]

    b0, b1 = bare(0), bare(1)
    m0, m1 = matched(0), matched(1)
    db = tuple(a-b for a, b in zip(b0, b1))
    dm = tuple(a-b for a, b in zip(m0, m1))
    if d >= 2:
        expected = (-1)**(d-1) * 3 * 2**(d-2)
        assert db[:2] == (0, expected)
        assert dm[:2] == (0, 0)
        for r in (2, 3):
            assert extra_leaves(0, r) - extra_leaves(1, r) == -expected
    if d == 4:
        assert (b0[1], b1[1], m0[2], m1[2]) == (73, 85, 26162, 26054)
    print("d", d, "n_bare", 2*M+1, "bare diff at M+1", db[1],
          "matched diff at M+3", dm[2],
          "matched diff / signed arm count",
          (dm[2], (-1)**(d-1)*k))
```
