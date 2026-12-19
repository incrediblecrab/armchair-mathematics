```python
from itertools import product
from math import comb
import numpy as np

def compositions(total, size):
    if size == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for tail in compositions(total - i, size - 1):
                yield (i,) + tail

# Site order within each column: 0, U_j, V_j.
# The picked count at 0 is uniquely determined modulo b by the
# other two picked counts, since each column total is 0 modulo b.
def tables(b):
    ans = []
    for y0, x0, y1, x1 in product(range(b), repeat=4):
        a = -y0 - y1 - x1
        c = -x0 - y1 - 2*x1
        # Invert [[1,2],[2,5]] to recover the last two counts.
        y2, x2 = (5*a - 2*c) % b, (c - 2*a) % b
        v = tuple(z for y, x in ((y0,x0),(y1,x1),(y2,x2))
                  for z in ((-y-x) % b, y, x))
        if sum(v) == 4*b:
            assert (y0 + y1 + x1 + y2 + 2*x2) % b == 0
            assert (x0 + y1 + 2*x1 + 2*y2 + 5*x2) % b == 0
            ans.append(v)
    return np.array(ans, dtype=np.int16).reshape((-1,9))

def analyze(b):
    V = tables(b)
    print("base", b, "unrestricted 4b tables", len(V))
    def mask(bits):
        return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")
    masks = [[mask(V[:,i] <= h) for h in range(b)] for i in range(9)]
    # For q=b*r, floor((q-1-d_i)/r)=b-1-floor(d_i/r).
    # At critical length sum d_i=q-5, so sum floor(d_i/r)<=b-1.
    # It suffices to cover all compositions of b-1, by monotonicity.
    for total in sorted({b-1} | ({b-5} if b >= 5 else set())):
        exact_indexed = (b == 9 and total == 4)
        cases = failed = 0
        first_fail = worst = indexed_worst = None
        for d in compositions(total, 9):
            m = tuple(b-1-x for x in d)
            bits = (1 << len(V)) - 1
            for i, h in enumerate(m):
                bits &= masks[i][h]
            n = bits.bit_count()
            cases += 1
            if n == 0:
                failed += 1
                if first_fail is None:
                    first_fail = d
            if worst is None or n < worst[0]:
                worst = (n, d)
            if exact_indexed:
                w = np.ones(len(V), dtype=object)
                for i, h in enumerate(m):
                    lut = np.array([comb(h,t) if t <= h else 0 for t in range(b)], dtype=object)
                    w *= lut[V[:,i]]
                assert np.count_nonzero(w) == n
                N = sum(w)
                if indexed_worst is None or N < indexed_worst[0]:
                    indexed_worst = (N, m, n)
        print(" deficit total", total, "profiles", cases, "uncovered", failed,
              "first failing deficit", first_fail, "minimum (#tables, deficit)", worst)
        if exact_indexed:
            print(" exact minimum (indexed N_36, capacities, #tables)", indexed_worst)

for b in (3, 9):
    analyze(b)
```
