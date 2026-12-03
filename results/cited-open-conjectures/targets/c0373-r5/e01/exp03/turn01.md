```python
from math import prod

def partitions(r, cap):
    if r == 0:
        yield ()
    for m in range(min(r, cap), 0, -1):
        for rest in partitions(r - m, m):
            yield (m,) + rest

def hook_product(mu):
    return prod(width - col + sum(w > col for w in mu[i + 1:])
                for i, width in enumerate(mu) for col in range(width))

terms = {}
for r in range(17):
    terms[r] = []
    for mu in partitions(r, r):
        padded = mu + (0,) * (r - len(mu))
        shifts = tuple(i - r - m for i, m in enumerate(padded, 1))
        terms[r].append((shifts, hook_product(mu)))

def A(n, r):
    assert n >= 2*r
    total = 0
    for shifts, h in terms[r]:
        f, rem = divmod(prod(n + s for s in shifts), h)
        assert rem == 0
        total += f*f
    return total

degree = {(d, j): (2**(j+1))*d for d in range(4, 13) for j in range(1, 5)}
samples = {key: [] for key in degree}
first_negative = None
for n in range(10, 513 + max(degree.values()) + 2):
    base = {r: A(n, r) for r in range(min(16, n//2) + 1)}
    if n == 10:
        assert list(base.values()) == [1, 81, 2521, 38281, 296326, 1100902]
    row = base
    for j in range(1, 5):
        row = {r: v*v - row[r-1]*row[r+1] for r, v in row.items()
               if r-1 in row and r+1 in row}
        for d, v in row.items():
            key = (d, j)
            if key in degree and n <= 513 + degree[key] + 1:
                samples[key].append(v)
                if v < 0 and first_negative is None:
                    first_negative = (n, n-d, d, j, v,
                                      [base[r] for r in range(d-j, d+j+1)])

def signs(values):
    return tuple(sum((v > 0) - (v < 0) == s for v in values) for s in (-1, 0, 1))

print("First negative (n,k,d,j,Q,input window in increasing defect):", first_negative)
for j in range(1, 5):
    scanned, newton, minima = [], [], []
    increasing = full_degree = 0
    for d in range(4, 13):
        N, D = 2*(d+j), degree[d, j]
        vals = samples[d, j]
        finite, diffs = vals[:513-N], vals[513-N:]
        assert len(finite) == 513-N and len(diffs) == D+2
        increasing += all(a < b for a, b in zip(finite, vals[1:]))
        m = min(finite)
        minima.append((m, d, N + finite.index(m)))
        scanned.extend(finite)
        coeff = []
        for i in range(D+1):
            coeff.append(diffs[0])
            diffs = [b-a for a, b in zip(diffs, diffs[1:])]
        assert diffs == [0]
        newton.extend(coeff)
        full_degree += coeff[-1] != 0
        if min(coeff) < 0:
            i = next(i for i, c in enumerate(coeff) if c < 0)
            print("Negative Newton coefficient (d,j,i,value):", d, j, i, coeff[i])
        if (d, j) == (4, 1):
            print("Spot check (Q(10), Q(513), highest difference):",
                  finite[0], coeff[0], coeff[-1])
    print(f"j={j}: finite signs (-,0,+)={signs(scanned)};"
          f" Newton signs (-,0,+)={signs(newton)};"
          f" minimum (Q,d,n)={min(minima)};"
          f" strictly increasing through 513={increasing}/9;"
          f" degrees attain bound={full_degree}/9")
```
