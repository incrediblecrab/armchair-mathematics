```python
from itertools import accumulate
from math import factorial
from time import monotonic

def gamma_rows(limit):
    c = [0, 1]
    B = [None, [1]]
    pascal = [[1]]
    for n in range(2, limit + 1):
        d = n - 2
        if d:
            row = pascal[-1]
            pascal.append([1] + [a+b for a, b in zip(row, row[1:])] + [1])
        c = [0] + [c[b-1] + ((n-1)*c[b] if b < n else 0)
                   for b in range(1, n+1)]
        h = [0] * (d+1)
        delta = [0] * n
        for b in range(1, n):
            for j, v in enumerate(B[b]):
                w = c[b]*v
                h[j] += w
                if b <= n-2:
                    delta[j+1] += w
                    delta[j+n-b] -= w
        B.append(list(accumulate(delta))[:-1])
        h = [a+b for a, b in zip(h, B[n])]
        assert h == h[::-1] and h[0] == factorial(n-1)
        g = []
        for k in range(d//2 + 1):
            g.append(h[k] - sum(v*pascal[d-2*i][k-i]
                                for i, v in enumerate(g)))
        yield n, g

def mesh_certificate(n, g, density):
    # Evaluate G(-u) at increasing positive dyadics. A full degree's
    # worth of sign changes certifies distinct negative roots without
    # computing huge Sturm remainders. A shortfall is inconclusive.
    d = len(g)-1
    lead, tail = g[-1], g[-2::-1]
    exps = [a.bit_length()-b.bit_length() for a, b in zip(g, g[1:])]
    previous, changes = 1, 0
    for e in range(min(exps)-2, max(exps)+3):
        div = 6*(32+e*e)
        wanted = (density*n*32 + div-1)//div
        k = (max(1, wanted)-1).bit_length()
        m = 1 << k
        for a in range(m, 2*m):
            power = e-k
            value = lead
            if power >= 0:
                x = -(a << power)
                for v in tail:
                    value = value*x + v
            else:
                x, q = -a, -power
                for shift, v in zip(range(q, (d+1)*q, q), tail):
                    value = value*x + (v << shift)
            if value:
                sign = 1 if value > 0 else -1
                changes += sign != previous
                previous = sign
    changes += previous != (-1)**d
    return changes

start = monotonic()
last = 72
for n, g in gamma_rows(400):
    if n == 8:
        assert g == [5040, 147518, 416724, 85680]
    if n < 73:
        continue
    assert min(g) > 0
    d = len(g)-1
    for density in (1, 2, 4, 8):
        changes = mesh_certificate(n, g, density)
        if changes == d or monotonic()-start > 225:
            break
    if changes != d:
        print("Unresolved by sign mesh (not a counterexample):",
              n, "degree", d, "certified sign changes", changes, flush=True)
        break
    last = n
    if n == 73 or n % 50 == 0:
        print("n", n, "degree", d, "exact negative sign changes", changes,
              flush=True)
    if monotonic()-start > 225:
        break
print("Consecutive extension certified: 73 through", last,
      "; elapsed seconds:", round(monotonic()-start, 2))
```
