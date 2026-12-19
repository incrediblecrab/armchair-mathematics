```python
from fractions import Fraction
from math import comb, factorial, prod

expected = {
    13: Fraction(38647, 637408200),
    14: Fraction(89, 3049800),
    15: Fraction(1491197, 105867707400),
    16: Fraction(1720463, 252453763800),
}

for w, expected_slope in expected.items():
    lam = (*range(w, 4, -1), 3, 1)
    stride = w + 1
    cells = sum(1 << (r*stride + c)
                for r, length in enumerate(lam)
                for c in range(r, r + length)
                if (r, c) not in {(0, 0), (0, 1)})
    d = cells.bit_count()
    n = d + 2
    west = cells & (cells << 1)
    north = cells & (cells << stride)

    # Pack descent counts into digits wider than the number of row interleavings.
    row_lengths = (lam[0] - 2, *lam[1:])
    bits = (factorial(d) // prod(map(factorial, row_lengths))).bit_length()
    digit = (1 << bits) - 1
    layer = {0: {-1: 1}}
    for _ in range(d):
        nxt = {}
        for ideal, by_last_row in layer.items():
            avail = ((cells ^ ideal) & (~west | (ideal << 1))
                     & (~north | (ideal << stride)))
            total = sum(by_last_row.values())
            while avail:
                b = avail & -avail
                avail ^= b
                r = (b.bit_length() - 1) // stride
                desc = sum(v for prev, v in by_last_row.items() if prev > r)
                dest = nxt.setdefault(ideal | b, {})
                dest[r] = dest.get(r, 0) + total - desc + (desc << bits)
        layer = nxt

    packed = sum(layer[cells].values())
    e = []
    while packed:
        e.append(packed & digit)
        packed >>= bits
    assert e[0] == 1 and len(e) <= d

    # The forced straight prefix (1,1),(1,2) introduces no descents.
    deriv = [sum(Fraction((-1)**(q+s) * a, n * comb(n-1, q+s))
                 for q, a in enumerate(e)) for s in range(3)]
    slope = sum(Fraction((-1)**q * a, d * comb(d-1, q))
                for q, a in enumerate(e))
    assert slope == deriv[0] - 2*deriv[1] + deriv[2] == expected_slope

    # Expand d! Omega(t) from the independently counted extensions.
    coeff = [0] * (d+1)
    for q, a in enumerate(e):
        p = [1]
        for k in range(-q, d-q):
            p = [k*p[0], *(p[i-1] + k*p[i] for i in range(1, len(p))), p[-1]]
        for i, v in enumerate(p):
            coeff[i] += a*v
    assert coeff[0] == 0 and Fraction(coeff[1], factorial(d)) == slope
    vals = [sum(a * comb(t+d-1-q, d) for q, a in enumerate(e)) for t in range(4)]
    print("width", w, "degree", d, "F'(0,-1,-2)", *map(str, deriv),
          "skew slope", slope, "positive nonconstant coefficients",
          sum(v > 0 for v in coeff[1:]), "Omega(0..3)", vals, flush=True)
```
