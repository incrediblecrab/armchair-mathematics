```python
from fractions import Fraction
from math import comb, factorial
import numpy as np

def cells_of(b, u):
    lam = (b+9, b+7, b+5, 6, 5, 3, 2, 1)
    mu = (7+u, 6, 5, 0, 0, 0, 0, 0)
    return [(r, c) for r, (l, m) in enumerate(zip(lam, mu), 1)
            for c in range(r+m, r+l)]

def proper_chains(cells, S):
    bit = {p: 1 << k for k, p in enumerate(cells)}
    ideals = [0]
    for r, c in cells:
        x = bit[r, c]
        need = bit.get((r, c-1), 0)
        if r != 4 or c in S:
            need |= bit.get((r-1, c), 0)
        ideals += [a | x for a in ideals if a & need == need]

    index = {a: i for i, a in enumerate(ideals)}
    steps = []
    for x in bit.values():
        dst = [i for i, a in enumerate(ideals) if a & x and (a ^ x) in index]
        src = [index[ideals[i] ^ x] for i in dst]
        steps.append((np.array(dst, dtype=np.intp), np.array(src, dtype=np.intp)))

    # Adding cells in row-major order counts each ideal inclusion once.
    f = np.zeros(len(ideals), dtype=object)
    f[0] = 1
    C = [0]
    for _ in cells:
        g = f.copy()
        for dst, src in steps:
            g[dst] += g[src]
        f = g - f
        C.append(int(f[-1]))
    assert C[1] == 1 and C[2] == len(ideals)-2 and C[-1] > 0
    return C

def descent_chains(cells, reverse):
    # Independently append one cell at a time; the next cell in each row
    # is forced. Pack the descent histogram in base 2**width without carries.
    d = len(cells)
    width = factorial(d).bit_length()
    bit = {p: 1 << k for k, p in enumerate(cells)}
    rows = [sum(bit[p] for p in cells if p[0] == r) for r in range(1, 9)]
    vertical = {}
    for (r, c), x in bit.items():
        required = bit.get((r-1, c), 0)
        if reverse and c in (8, 9):
            if r == 4:
                required = 0
            elif r == 3:
                required |= bit[4, c]
        vertical[x] = required

    level = {0: {-1: 1}}
    for _ in cells:
        nxt = {}
        for a, endings in level.items():
            for r, row in enumerate(rows):
                missing = row & ~a
                x = missing & -missing
                if not x or vertical[x] & ~a:
                    continue
                z = sum(v << (width if last > r else 0)
                        for last, v in endings.items())
                target = nxt.setdefault(a | x, {})
                target[r] = target.get(r, 0) + z
        level = nxt
    packed = sum(level[(1 << d)-1].values())
    digit = (1 << width)-1
    A = [(packed >> (width*k)) & digit for k in range(d)]
    assert 0 < sum(A) <= factorial(d)
    return [0] + [sum(A[k]*comb(d-1-k, j-1-k) for k in range(j))
                  for j in range(1, d+1)]

def slope(C):
    return sum(Fraction((-1)**(j-1)*v, j) for j, v in enumerate(C) if j)

def scaled_coefficients(C):
    d = len(C)-1
    a, falling = [0]*(d+1), [1]
    for j in range(1, d+1):
        falling = [v-(j-1)*w for v, w in zip([0]+falling, falling+[0])]
        scale = C[j]*(factorial(d)//factorial(j))
        for k, v in enumerate(falling):
            a[k] += scale*v
    return a

print("b u d | L_empty L_8 L_9 L_both I | positive_nonconstant_coefficients", flush=True)
for b in (4, 6, 8):
    for u in (1, 2, 3):
        cells = cells_of(b, u)
        assert ({c for r, c in cells if r == 3} &
                {c for r, c in cells if r == 4}) == {8, 9}
        C0, C8, C9, CB = [proper_chains(cells, S)
                          for S in ((), (8,), (9,), (8, 9))]
        interaction = [z-x-y+w for w, x, y, z in zip(C0, C8, C9, CB)]
        assert CB == descent_chains(cells, False)
        # Reversed edges are strict under row-major labels: these fillings
        # violate both original inequalities, so inclusion-exclusion applies.
        assert interaction == descent_chains(cells, True)
        L0, L8, L9, LB, I = map(slope, (C0, C8, C9, CB, interaction))
        assert L0 == 0 and I == LB-L8-L9
        d = len(cells)
        a = scaled_coefficients(CB)
        assert a[0] == 0 and Fraction(a[1], factorial(d)) == LB
        print(b, u, d, "|", L0, L8, L9, LB, I, "|",
              sum(v > 0 for v in a[1:]), flush=True)
        if any(v < 0 for v in a):
            print("COUNTEREXAMPLE", b, u, "C_1,...,C_d =", CB[1:],
                  "negative coefficients =",
                  [(k, str(Fraction(v, factorial(d))))
                   for k, v in enumerate(a) if v < 0], flush=True)
```
