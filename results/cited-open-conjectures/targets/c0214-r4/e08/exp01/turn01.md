```python
from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import comb, factorial, lcm

def diagram(part):
    return {(i, j) for i, size in enumerate(part, 1) for j in range(i, i + size)}

@cache
def interpolation(n):
    D = lcm(*range(1, n + 1))
    return D, [(-1)**(j - 1) * comb(n, j) * (D // j) for j in range(1, n + 1)]

def slope(V, n):
    D, weights = interpolation(n)
    return Fraction(sum(w * sum(row) for w, row in zip(weights, V)), D)

def step(V, letter):
    if letter == "E":
        return [list(accumulate(row)) for row in V]
    return [list(accumulate(reversed(row)))[::-1] for row in V]

def experiment(lam):
    cells = sorted(diagram(lam) - diagram((2,)))
    size = len(cells)
    ix = {p: i for i, p in enumerate(cells)}
    tip = 1 << ix[1, lam[0]]
    pred = [sum(1 << ix[q] for q in ((i-1, j), (i, j-1)) if q in ix)
            for i, j in cells]
    ideals = [I for I in range(1 << size)
              if all(not (I >> p & 1) or I & req == req for p, req in enumerate(pred))]
    below = [[a for a, I in enumerate(ideals) if I & J == I] for J in ideals]
    above = [[b for b, J in enumerate(ideals) if I & J == I] for I in ideals]
    crossings = [(a, b) for a, I in enumerate(ideals) if not I & tip
                 for b in above[a] if ideals[b] & tip]

    def powers(limit, strict):
        lo = [[a for a in row if not strict or a != b] for b, row in enumerate(below)]
        hi = [[b for b in row if not strict or b != a] for a, row in enumerate(above)]
        f = [[int(I == 0) for I in ideals]]
        g = [[int(I == (1 << size) - 1) for I in ideals]]
        for _ in range(limit):
            f.append([sum(f[-1][a] for a in row) for row in lo])
            g.append([sum(g[-1][b] for b in row) for row in hi])
        return f, g

    def cross_count(left, right):
        return sum(left[a] * right[b] for a, b in crossings)

    # Homogeneous coefficients of the proposed moment density
    # H(x) = sum_i B[i] x^i (1-x)^(size-1-i).
    F, G = powers(size, True)
    B = [0] * size
    for k in range(1, size + 1):
        for s in range(1, k + 1):
            count = cross_count(F[s-1], G[k-s])
            r = k - s
            c = (-1)**(k-1) * comb(k-1, r) * count
            for u in range(size-k+1):
                B[r+u] += c * comb(size-k, u)

    @cache
    def moment(e, h):
        return Fraction(sum(b * factorial(e+i) * factorial(h+size-1-i)
                            for i, b in enumerate(B)), factorial(e+h+size))

    pairs = [(3,17), (13,7), (9,23), (17,15), (35,13), (17,47), (37,27)]
    limit = size + max(e+h for e, h in pairs)
    F, G = powers(limit, False)
    core = [[cross_count(F[a-1], G[t-a]) for a in range(1, t+1)]
            for t in range(1, limit+1)]
    signs = [0, 0, 0]  # negative, zero, positive
    minima = {}
    negative = []

    def record(V, word, e, h):
        val = slope(V, size+e+h)
        assert val == moment(e, h), (lam, word, val, moment(e,h))
        if val < 0 and not negative:
            negative.append((word, val))
        return val

    def visit(V, word, e, h):
        val = record(V, word, e, h)
        signs[1 + (val > 0) - (val < 0)] += 1
        L = len(word)
        if L not in minima or val < minima[L][0]:
            minima[L] = (val, word, 1)
        elif val == minima[L][0]:
            minima[L] = (*minima[L][:2], minima[L][2]+1)
        if L < 14:
            visit(step(V, "E"), word+"E", e+1, h)
            visit(step(V, "N"), word+"N", e, h+1)

    visit(core[:size+14], "", 0, 0)
    print("core", lam, "/ (2,); cells", size, "ideals", len(ideals), "B", B)
    print("lengths 0..14 negative/zero/positive:", signs)
    for L in (0, 1, 2, 4, 8, 14):
        v, w, multiplicity = minima[L]
        print("length, minimum, first minimizing word, #minimizers:", L, str(v), repr(w), multiplicity)

    long_signs = [0, 0, 0]
    long_min = None
    for e, h in pairs:
        words = {
            "E"*e + "N"*h,
            "N"*h + "E"*e,
            "E"*(e//3) + "N"*(h-2) + "E"*(e-e//3) + "NN",
            "".join("E" if (k+1)*e//(e+h) > k*e//(e+h) else "N" for k in range(e+h))
        }
        for word in sorted(words):
            assert (word.count("E"), word.count("N")) == (e, h)
            V = core[:size+len(word)]
            for letter in word:
                V = step(V, letter)
            v = record(V, word, e, h)
            long_signs[1 + (v > 0) - (v < 0)] += 1
            if long_min is None or v < long_min[0]:
                long_min = (v, e, h)
    print("long negative/zero/positive:", long_signs, "minimum and (e,h):", long_min)
    print("first negative:", negative)

for lam in [(4,3,1), (5,4,2,1)]:
    experiment(lam)
```
