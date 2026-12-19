```python
from bisect import bisect_left
from fractions import Fraction
from math import prod
from sympy import primerange

odd = list(map(int, primerange(3, 150)))

def minimum(j):
    k = 2**j
    ps = odd[:3*j + 1]
    L = 2 * prod(ps)
    q = 4 * L
    T = (3*k*k - 2*k) // 8
    m = 2**len(ps)

    # Start at 1; each step independently flips one CRT sign.
    steps = [(-2 * (L//p) * pow(L//p, -1, p)) % L for p in ps]
    def sums(start, steps):
        a = [start]
        for s in steps:
            a += [(v+s) % L for v in a]
        return a

    mid = len(ps)//2
    A = sums(1, steps[:mid])
    B = sorted(sums(0, steps[mid:]))
    B += [v+L for v in B]
    bins = max(1, m//65536)
    best = 4*L*L + 1
    rank = None
    witness = None
    first, carry = [], []
    seen = tested = 0

    def scan(points, base):
        nonlocal best, rank, witness, tested
        width = k-1
        for i in range(len(points)-width):
            x, y = points[i], points[i+width]
            d = (y-x)*(y+x)
            if d < best:
                best, rank = d, base+i+1
                witness = points[i:i+k]
        tested += max(0, len(points)-width)

    # Sort in disjoint slabs, retaining every window that crosses a slab edge.
    for t in range(bins):
        lo, hi = L*t//bins, L*(t+1)//bins
        block = []
        for a in A:
            off = L-a
            i = bisect_left(B, lo+off)
            h = bisect_left(B, hi+off, i)
            block.extend(b-off for b in B[i:h])
        block.sort()
        if len(first) < k-1:
            first.extend(block[:k-1-len(first)])
        points = carry + block
        scan(points, seen-len(carry))
        seen += len(block)
        carry = points[-(k-1):]

    scan(carry + [L+r for r in first], seen-len(carry))
    assert seen == tested == m == 2*k**3
    assert len(set(witness)) == k and all(r*r % q == 1 for r in witness)
    H, rem = divmod(best, q)
    assert rem == 0
    print("j k q R T rank x y H H/T:", j, k, q, 4*m, T, rank,
          witness[0], witness[-1], H, Fraction(H,T), flush=True)
    if H < T:
        x = witness[0]
        print("COUNTEREXAMPLE:", (T,q,x*x),
              "square indices:", [(r*r-x*x)//q for r in witness], flush=True)
    return H

assert minimum(6) == 1999412540324974892
for j in (7, 8):
    minimum(j)

# Infinite-tail certificate. Fix signs on the largest j-3 odd primes:
# some 8 of the 2**j roots share them. Each remaining prime has equal
# signs on >=12 of the 28 pairs. Multiplying pair differences gives
# (W^2/q)^7 >= F^7/(2^7 U), F=fixed product, U=remaining product.
# For b the smallest fixed prime, F^7/U >= b^(5*j-25).
# Check the base and induction multiplier for b^(5*j-25) > 4^(7*j).
j = 9
b = odd[2*j+4]
print("tail: j, smallest fixed prime, base comparison, multiplier comparison:",
      j, b, (b**(5*j-25), 4**(7*j)), (b**5, 4**7))
assert b**(5*j-25) > 4**(7*j) and b**5 > 4**7
```
