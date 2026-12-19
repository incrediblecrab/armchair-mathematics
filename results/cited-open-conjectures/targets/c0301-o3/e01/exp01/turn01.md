```python
W = 20

def row_options(start):
    options = [(0, ())]
    for j, i in enumerate(range(start, W + 1, 2)):
        if i <= 0:
            continue
        options += [
            (w + m*i, cells + ((j, m),))
            for w, cells in options
            for m in range(1, (W - w)//i + 1)
        ]
    return sorted(options)

# In columns -1 through 26, both row types have 14 allowed cells.
options = (row_options(0), row_options(-1))

def path_counts(profile):
    k = sum(profile)
    a, b, c, d, e = profile
    boundary = (a, b, 0, c, 0, d, e)
    counts = [0] * (W + 1)

    def visit(r, weight, prev):
        if r == 0:
            base = [0] * 14
        else:
            pairs = list(map(max, prev, prev[1:]))
            base = [prev[0]] + pairs if r % 2 else pairs + [prev[-1]]
        base[0] += boundary[r]
        if base[0] > k:
            return

        for cost, cells in options[r % 2]:
            if weight + cost > W:
                break
            if any(base[j] + m > k for j, m in cells):
                continue
            if r == 6:
                counts[weight + cost] += 1
            else:
                h = base.copy()
                for j, m in cells:
                    h[j] += m
                visit(r + 1, weight + cost, h)

    visit(0, 0, None)
    return counts

def product_counts(profile):
    M = 2*sum(profile) + 8
    lam = [sum(profile[i:]) for i in range(5)]
    exps = []
    for i in range(1, 5):
        for j in range(i + 1, 5):
            exps.extend((lam[i] - lam[j] - i + j, lam[i] + lam[j] + 9 - i - j))
    assert all(0 < x < M for x in exps)
    coeff = [1] + [0] * W
    for d in range(1, W + 1):
        power = 4*(d % M == 0) - 3 - int(d % 2 == 0)
        for x in exps:
            power += int((d - x) % M == 0) + int((d + x) % M == 0)
        for _ in range(max(power, 0)):
            for w in range(W, d - 1, -1):
                coeff[w] -= coeff[w - d]
        for _ in range(max(-power, 0)):
            for w in range(d, W + 1):
                coeff[w] += coeff[w - d]
    return sorted(exps), coeff

for k in (3, 4, 5):
    A, B = (k-2, 1, 0, 0, 1), (k-3, 3, 0, 0, 0)
    exps, rhs = product_counts(A)
    assert (exps, rhs) == product_counts(B)
    ca, cb = path_counts(A), path_counts(B)
    print(f"k={k}, theta exponents={exps}")
    print(f"A={A}: {ca}\nB={B}: {cb}\nproduct: {rhs}")
    print("first mismatch (weight, A, B, product):",
          next(((w, ca[w], cb[w], rhs[w]) for w in range(W + 1)
                if not ca[w] == cb[w] == rhs[w]), None), flush=True)
```
