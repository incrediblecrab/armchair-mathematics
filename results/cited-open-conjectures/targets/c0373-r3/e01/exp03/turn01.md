```python
from math import factorial, prod

def partitions(s, cap):
    if s == 0:
        yield ()
    for t in range(min(s, cap), 0, -1):
        for rest in partitions(s - t, t):
            yield (t,) + rest

def hook_product(shape):
    return prod(t - j + sum(u > j for u in shape[i+1:])
                for i, t in enumerate(shape) for j in range(t))

shapes = [list(partitions(e, e)) for e in range(17)]
terms = []
for e, parts in enumerate(shapes):
    terms.append([
        (tuple(range(e - len(mu))) +
         tuple(e + t - j for j, t in enumerate(mu, 1)), hook_product(mu))
        for mu in parts
    ])

def initial_row(n):
    row = []
    for group in terms:
        total = 0
        for offsets, hooks in group:
            dim, rem = divmod(prod(n - t for t in offsets), hooks)
            assert rem == 0
            total += dim * dim
        row.append(total)
    return row

def L_inner(row):
    return [b*b - a*c for a, b, c in zip(row, row[1:], row[2:])]

# Independent check of all 17 starting counts using full-shape hooks.
assert initial_row(32) == [
    sum((factorial(32) // hook_product((32-e,) + mu))**2 for mu in parts)
    for e, parts in enumerate(shapes)
]

start = 32
degree = {(r, d): (2 << r)*d for r in range(1, 5) for d in range(4, 13)}
samples = {key: [] for key in degree}
for n in range(start, start + max(degree.values()) + 2):
    row = initial_row(n)
    for r in range(1, 5):
        row = L_inner(row)  # index 0 now represents deficit r
        for d in range(4, 13):
            if n <= start + degree[r, d] + 1:
                samples[r, d].append(row[d-r])

for r in range(1, 5):
    signs = [0, 0, 0]  # negative, zero, positive at n=32
    bases = []
    least = None
    for d in range(4, 13):
        v = samples[r, d]
        col = []
        for j in range(degree[r, d] + 1):
            c = v[0]
            col.append(c)
            signs[1 + (c > 0) - (c < 0)] += 1
            if least is None or c < least[0]:
                least = (c, d, j)
            v = [b-a for a, b in zip(v, v[1:])]
        assert v == [0]  # extra sample checks the degree bound
        for n in range(start, 4097):
            if col[0] < 0:
                window = initial_row(n)[d-r:d+r+1]
                print("COUNTEREXAMPLE n,k,d,r,Q =", n, n-d, d, r, col[0])
                print("Initial counts in increasing deficit order:", window)
                for _ in range(r):
                    window = L_inner(window)
                assert window == [col[0]]
                break
            if min(col) >= 0:
                bases.append((d, n, col[0] > 0))
                break
            for j in range(len(col)-1):
                col[j] += col[j+1]
        else:
            print("No negative value through 4096; tail unresolved:", r, d)
    print("r =", r, "Newton signs (-,0,+) at 32:", signs,
          "minimum (value,d,order):", least)
    print("Tail certificates (d,base,positive constant):", bases)
print("Example Q(r=1,d=4,n=32):", samples[1, 4][0])
```
