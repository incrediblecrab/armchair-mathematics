```python
from collections import defaultdict
from math import comb, factorial
import sys

sys.set_int_max_str_digits(0)

def test_row(n, row):
    a = row
    for r in range(13):
        squares = [x*x for x in a[1:-1]]
        products = [x*y for x, y in zip(a[:-2], a[2:])]
        if all(u >= 3*v for u, v in zip(squares, products)):
            return "certified", r, None
        if r == 12:
            return "unresolved", r, None
        b = [0] + [u-v for u, v in zip(squares, products)] + [0]
        for k in range(1, n+1):
            if b[k] < 0:
                return "negative", r+1, (k, *a[k-1:k+2], b[k])
        a = b

def run(N):
    # For length h, bit lambda_i+h-i is set (1-based i).
    # Thus the first row length is mask.bit_length()-h.
    layer = [{0: 1}]
    certified = defaultdict(list)
    failures, unresolved = [], []
    first = None
    for n in range(N+1):
        row = [0]*(n+2)
        nxt = [{} for _ in range(n+2)] if n < N else None
        for h, parents in enumerate(layer):
            if nxt is not None:
                same, longer = nxt[h], nxt[h+1]
            for mask, f in parents.items():
                row[mask.bit_length()-h] += f*f
                if nxt is None:
                    continue
                # Add a new bottom row, or move an existing row's bit
                # up one position if that position is vacant.
                child = (mask << 1) | 2
                longer[child] = longer.get(child, 0) + f
                movable = mask & ~(mask >> 1)
                while movable:
                    bit = movable & -movable
                    child = mask + bit
                    same[child] = same.get(child, 0) + f
                    movable -= bit
            parents.clear()
        if n:
            assert row[0] == row[-1] == 0 and row[1] == row[n] == 1
            assert sum(row) == factorial(n)
            assert sum(row[1:3]) == comb(2*n, n)//(n+1)
            status, r, witness = test_row(n, row)
            if status == "certified":
                certified[r].append(n)
            elif status == "negative":
                failures.append((n, witness[0], r))
                if first is None:
                    first = (n, r, row[1:-1], witness)
            else:
                unresolved.append(n)
        layer = nxt

    for r, ns in sorted(certified.items()):
        print("First factor-3 depth", r, ": n =", ns)
    print("Negative (n,k,r):", failures)
    print("Unresolved at depth 12:", unresolved)
    if first is not None:
        n, r, row, (k, left, center, right, value) = first
        print("Witness (n,k,r):", (n,k,r))
        print("Original row, starting at k=1:", row)
        print("Previous left, center, right:", left, center, right)
        print("Center squared minus neighbor product:", value)

run(60)
```
