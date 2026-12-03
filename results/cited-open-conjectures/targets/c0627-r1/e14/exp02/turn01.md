```python
from itertools import product
from math import comb, prod

def caps(d):
    a = (d - 5) // 2
    return (2*d-1, 3*d-1, 3*d-1,
            3*d-1, 2*d-1, 3*d-1,
            3*d-1, 3*d-1, d-a, d+a+4)

def check(d):
    q, a = 3*d, (d-5)//2
    c = caps(d)  # row-major plain lifts, then the shifted lift at 22
    assert sum(c) == 8*q-4
    cell_caps = c[:8] + (c[8]+c[9],)
    rows_ok = col1_ok = allocations = hits = 0
    for y in product(*(range(n//d + 1) for n in cell_caps)):
        rows = tuple(sum(y[i:i+3]) for i in (0, 3, 6))
        if sum(rows) != 12 or any(r % 3 for r in rows):
            continue
        rows_ok += 1
        assert rows == (3, 3, 6) and y[8] == 2
        if sum(y[1::3]) % 3:
            continue
        col1_ok += 1
        lo, hi = max(0, d*y[8]-c[8]), min(d*y[8], c[9])
        assert (lo, hi) == (d+a, d+a+4)
        for shifted in range(lo, hi+1):
            allocations += 1
            hits += (d*sum(y[2::3]) + 3*shifted) % q == 0

    h = d//3
    def gap(start):
        return min(min(s % h, (-s) % h) for s in range(start, start+5))
    assert hits == 0 and gap(a) == max(map(gap, range(h))) == (h-5)//2

    x = (2*d-1, 2*d, 2*d+1, 2*d, 1, d-1, 2*d+1, d-1, 0, 0)
    assert all(0 <= n <= b for n, b in zip(x, c)) and sum(x) == 4*q
    coords = (sum(x[3:6]), sum(x[6:]), x[1]+x[4]+x[7],
              x[2]+x[5]+x[8]+4*x[9])
    assert coords == (q,)*4
    weight = prod(comb(b, n) for b, n in zip(c, x))
    assert weight == (2*d-1)*comb(3*d-1, d-1)**4*comb(3*d-1, d-2)**2
    print(f"d={d} q={q} T={sum(c)} gap={gap(a)} row_profiles={rows_ok} "
          f"after_col1={col1_ok} allocations={allocations} restricted_hits={hits}")
    if d == 27:
        print("witness:", x, "integer coordinate sums:", coords, "indexed weight:", weight)
    return weight

# Independently count the entire indexed coefficient at the first parameter.
# For each row and size, tabulate its two column coordinates modulo q.
def full_count(d):
    q, c = 3*d, caps(d)
    def row_table(bounds, size):
        b0, b1, b2, bs = bounds
        choose = [[comb(b, n) for n in range(b+1)] for b in bounds]
        out = {}
        for x0 in range(min(b0, size)+1):
            for x1 in range(max(0, size-x0-b2-bs), min(b1, size-x0)+1):
                t = size-x0-x1
                w = choose[0][x0]*choose[1][x1]
                for s in range(max(0, t-b2), min(t, bs)+1):
                    key = (x1 % q, (t+3*s) % q)
                    out[key] = out.get(key, 0) + w*choose[2][t-s]*choose[3][s]
        assert sum(out.values()) == comb(sum(bounds), size)
        return out

    bounds = (c[:3]+(0,), c[3:6]+(0,), c[6:])
    tables = [{j: row_table(b, j*q) for j in range(sum(b)//q+1)} for b in bounds]
    total = 0
    for margins in product(*tables):
        if sum(margins) != 4:
            continue
        A, B, C = sorted((t[j] for t, j in zip(tables, margins)), key=len)
        get = C.get
        for (u, v), w in A.items():
            total += w*sum(z*get(((-u-i) % q, (-v-j) % q), 0)
                           for (i, j), z in B.items())
    return total

first_weight = check(27)
for m in (4, 5, 6):
    check(3**m)
N = full_count(27)
assert first_weight <= N <= comb(644, 324)
print("exact unrestricted N_324 at d=27:", N)
```
