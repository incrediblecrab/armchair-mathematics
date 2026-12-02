```python
from collections import Counter, defaultdict
from math import factorial

# Robinson-Schensted: square the number of tableaux of each shape.
shapes = {(): 1}
P = [[1]]
for s in range(1, 11):
    children = defaultdict(int)
    for shape, count in shapes.items():
        for i in range(len(shape) + 1):
            width = shape[i] if i < len(shape) else 0
            if i == 0 or shape[i - 1] > width:
                child = shape[:i] + (width + 1,) + shape[i + 1:]
                children[child] += count
    shapes = children
    row = [0] * (s + 1)
    for shape, count in shapes.items():
        row[shape[0]] += count * count
    assert sum(row) == factorial(s)
    P.append(row)

def cutoff(terms):
    N = 0
    for slope, intercept in terms:
        if slope:
            N = max(N, -(intercept // slope))
        else:
            assert intercept >= 0
    return N

for m in range(3, 11):
    a, b = P[m - 1] + [0], P[m]
    lower = [(a[k], a[k - 1] - b[k]) for k in range(1, m + 1)]
    upper = [(a[k - 1], a[k] - b[k]) for k in range(1, m + 1)]
    L, U = cutoff(lower), cutoff(upper)
    N = max(L, U)
    witnesses = [(name, k, slope * (N - 1) + intercept)
                 for name, terms in [('u=1', lower), ('u=n', upper)]
                 for k, (slope, intercept) in enumerate(terms, 1)
                 if slope * (N - 1) + intercept < 0]
    assert witnesses
    print(f"m={m}: endpoint cutoffs {L}, {U}; N={N}; at N-1: {witnesses}")

    unresolved = defaultdict(list)
    for n in range(261, N):
        degrees = set()
        for k in range(1, m + 1):
            A, C, B = a[k], a[k - 1], b[k]
            # At u=1 the residual is n*A+C-B, independent of ell.
            if n * A + C < B:
                degrees.update(range(k + 1, k + n + 1))
            # At u=n-ell+1 it is (n+1)*C + ell*(A-C) - B.
            # At ell=n this equals the already-tested u=1 residual.
            elif A + n * C < B:
                assert A > C
                last_ell = min(n, (B - 1 - (n + 1) * C) // (A - C))
                degrees.update(range(k + 1, k + last_ell + 1))
        for d in degrees:
            unresolved[d].append(n)
    print("  gap pairs:", max(0, N - 261),
          "undecided (n,d):", sum(map(len, unresolved.values())))
    for d, ns in sorted(unresolved.items()):
        runs = []
        for n in ns:
            if runs and runs[-1][1] == n - 1:
                runs[-1][1] = n
            else:
                runs.append([n, n])
        print("  degree", d, "exact convolution needed on", runs)
```
