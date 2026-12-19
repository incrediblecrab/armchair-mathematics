```python
from bisect import bisect_left
from itertools import product
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

def diagrams(w):
    def visit(rem, last, n, prefix):
        x, y, z = rem
        if n == 1:
            if rem > last:
                yield prefix + (rem,)
            return
        # The remaining first coordinates are nondecreasing.
        for i in range(max(0, last[0]), x // n + 1):
            for j in range(y + 1):
                for k in range(z + 1):
                    a = (i, j, k)
                    if a > last:
                        yield from visit((x-i, y-j, z-k), a, n-1, prefix+(a,))
    return list(visit(w, (-1,-1,-1), 6, ()))

raising = ((-1,1,0), (0,-1,1))

def blocks(w, basis):
    ds = [d for d in product(*(range(i+1) for i in w)) if 1 <= sum(d) <= 6]
    rows = {}
    for col, A in enumerate(basis):
        for d in [*raising, *ds]:
            for i, a in enumerate(A):
                b = tuple(x-y for x, y in zip(a, d))
                if min(b) < 0 or b in A:
                    continue
                rest = A[:i] + A[i+1:]
                j = bisect_left(rest, b)
                B = rest[:j] + (b,) + rest[j:]
                sign = (-1 if (i-j) % 2 else 1)
                if d in raising:
                    c, slope = sign * (a[d.index(-1)] + 1), 0
                else:
                    c, slope = sign, sign * sum(b)
                row = rows.setdefault((d, B), {})
                assert col not in row
                row[col] = (c, slope)
    return rows

def matrix(rows, n, component):
    data = {}
    for i, row in enumerate(rows):
        v = {j: ZZ(pair[component]) for j, pair in row.items() if pair[component]}
        if v:
            data[i] = v
    return DomainMatrix(data, (len(rows), n), ZZ)

control = tuple(sorted(((0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(1,1,0))))
print("weight | determinants | raising-kernel dim | HW nullities: classical, q=1, formal | samples", flush=True)
for second in (2, 3):
    for k in range(4, 9):
        w = (k, second, 1)
        basis = diagrams(w)
        n = len(basis)
        rows = blocks(w, basis)
        if w == (4,2,1):
            j = basis.index(control)
            assert all(j not in row for row in rows.values())
        R = matrix([v for (d,B),v in rows.items() if d in raising], n, 0)
        H = R.nullspace().transpose()  # integer columns spanning ker(R) over Q
        h = H.shape[1]
        classical = [v for (d,B),v in rows.items() if d not in raising]
        small = [v for (d,B),v in rows.items() if 1 <= sum(d) <= 2]
        C = matrix(classical, n, 0) * H
        A = matrix(small, n, 0) * H
        B = matrix(small, n, 1) * H
        nc = h - C.rank()
        t = 1
        r1 = (A+B).rank()
        r = r1
        # An (r+1)-minor has degree <= r+1. If it vanishes at r+2
        # distinct integers, it vanishes identically; full column rank
        # at any one integer also settles the formal rank immediately.
        while r < h and t < r+2:
            t += 1
            r = max(r, (A + B.scalarmul(ZZ(t))).rank())
        print(w, n, h, (nc, h-r1, h-r), t,
              "FLAG" if h-r < nc else "", flush=True)
```
