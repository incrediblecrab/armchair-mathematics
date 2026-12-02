```python
from fractions import Fraction
from math import factorial
from operator import add

def count_all_arms(k, A):
    cells = [(r, c) for r in range(k) for c in range(r, k)]
    bit = {cell: 1 << i for i, cell in enumerate(cells)}
    ideals = [0]
    for r, c in cells:
        pred = bit.get((r-1, c), 0) | bit.get((r, c-1), 0)
        ideals += [I | bit[r, c] for I in ideals if I & pred == pred]
    index = {I: i for i, I in enumerate(ideals)}
    assert len(index) == 2**k
    edges = [[(i, index[I | b]) for i, I in enumerate(ideals)
              if not I & b and (I | b) in index] for b in bit.values()]
    needs_arm = [i for i, I in enumerate(ideals) if I & bit[0, k-1]]
    full = index[(1 << len(cells)) - 1]

    # A full-shape ideal is (I,b): core ideal I and arm prefix of length b.
    # It is valid exactly when b > 0 or the top-right core cell is absent.
    v = [[0] * (A+1) for I in ideals]
    v[index[0]][0] = 1
    counts = [v[full][:]]
    for t in range(1, len(cells)+A+2):
        for row in v:
            for b in range(1, A+1):
                row[b] += row[b-1]
        # Sum over core subideals by adding new cells in row-major order.
        # Each pair I subset J contributes once, in the unique sorted order.
        for layer in edges:
            for i, j in layer:
                v[j] = list(map(add, v[j], v[i]))
        for i in needs_arm:
            v[i][0] = 0
        counts.append(v[full][:])
    return counts

def scaled_coefficients(values, n):
    # Newton interpolation at 0,...,n, without assuming reciprocity roots.
    scale = factorial(n)
    w = []
    d = values
    for j in range(n+1):
        w.append(d[0] * (scale // factorial(j)))
        d = [y-x for x, y in zip(d, d[1:])]
    assert d == [0]  # held-out count at t=n+1
    p = [w[-1]]
    for j in reversed(range(n)):
        p = [x-j*y for x, y in zip([0]+p, p+[0])]
        p[0] += w[j]
    return p

signs = [0, 0, 0]
for k in range(4, 9):
    counts = count_all_arms(k, 64)
    ratios = set()
    for a in range(2, 65):
        n = k*(k+1)//2 + a
        vals = [row[a] for row in counts[:n+2]]
        assert vals[:3] == [0, 1, (2*a+1)*2**(k-1)]
        p = scaled_coefficients(vals, n)
        assert p[0] == 0 and sum(p) == factorial(n)
        for v in p[1:]:
            signs[1 + (v > 0) - (v < 0)] += 1
        linear = Fraction(p[1], factorial(n))
        ratios.add(linear * Fraction(factorial(a+2*k-1),
                                     factorial(a+k-2)*factorial(k)))
    print("k =", k, "distinct normalized linear coefficients:", sorted(ratios))
print("Independent full interpolation (negative, zero, positive), excluding constants:", signs)
```
