```python
from fractions import Fraction
from itertools import combinations
from math import comb, lcm, prod

A = 15
states = sorted(tuple(reversed(s)) + (0,) * (4 - len(s))
                for k in range(5) for s in combinations(range(1, A + 1), k))
index = {x: i for i, x in enumerate(states)}
edges = [[] for _ in range(4)]
for i, x in enumerate(states):
    for j in range(4):
        if x[j]:
            y = x[:j] + (x[j] - 1,) + x[j+1:]
            if y in index:
                edges[j].append((i, index[y]))

# A weak inclusion step raises the four row lengths in top-to-bottom order.
# Every comparable pair occurs exactly once in these four prefix sums.
maxsize = sum(range(A - 3, A + 1))
D = lcm(*range(1, maxsize + 1))
direct = {}
for n, m in combinations(range(1, A), 2):
    v = [0] * len(states)
    v[index[m, n, 0, 0]] = 1
    h = [0] * len(states)
    for k in range(1, maxsize - m - n + 1):
        w = v.copy()
        for axis in edges:
            for i, j in axis:
                w[i] += w[j]
        v = [u - z for u, z in zip(w, v)]  # strict k-step chains
        scale = (1 if k % 2 else -1) * (D // k)
        h = [u + scale*z for u, z in zip(h, v)]
    for i, (a, b, c, d) in enumerate(states):
        if d and m <= b and n <= c:
            direct[a, b, c, d, m, n] = Fraction(h[i], D)

checked = 0
for a in range(4, 29):
    den = lcm(*(6 * comb(a+r, r) for r in range(1, a)))
    mult = [0] + [den // (6 * comb(a+r, r)) for r in range(1, a)]
    K = Fraction(6, prod(range(a-3, a+1)))
    best, worstloss, maxT, count = None, -1, 0, 0
    for d, c, b in combinations(range(1, a), 3):
        B = (a-3)*(a-2)*(a-b-2)*mult[b]
        C = (a-3)*(c+1)*(a-c-4)*mult[c]
        E = (d+1)*(d+2)*(a-d-6)*mult[d]
        for m in range(2, b+1):
            p = max(c-m+1, 0)
            q = comb(d-m+2, 2) if d >= m else 0
            for n in range(1, min(c, m-1)+1):
                s = max(d-n+1, 0)
                T = p*s-q
                assert T >= 0
                x, y = T*B, s*C
                val = den+x+y+E
                loss = max(0, -x)+max(0, -y)+max(0, -E)
                shape = (a, b, c, d, m, n)
                if a <= A:
                    actual = direct[shape]
                    if actual != K*Fraction(val, den):
                        print("FORMULA MISMATCH", shape, "chain H", actual,
                              "proposed H", K*Fraction(val, den))
                        raise SystemExit
                    checked += 1
                if best is None or val < best:
                    best, argmin = val, shape
                if loss > worstloss:
                    worstloss, argloss = loss, shape
                maxT = max(maxT, T)
                count += 1
    assert maxT == (a-3)*(a-2)//2
    print("a", a, "shapes", count, "min H/K", Fraction(best, den),
          "at", argmin[1:], "max loss", Fraction(worstloss, den),
          "at", argloss[1:], "min H", K*Fraction(best, den))
assert checked == len(direct)
print("Independent exact chain agreements:", checked)
```
