```python
from math import comb, factorial, prod

rs = (17, 20, 24, 28, 32)
ms = {r: (2*r - 1, 2*r - 4, 3*r // 2) for r in rs}
sizes = {
    r: set(range(2*r, 4*r + 1)) | {s for m in ms[r] for s in (m-1, m)}
    for r in rs
}
fac = [factorial(i) for i in range(4*max(rs) + 1)]

def partitions(t, cap):
    if t == 0:
        yield ()
    else:
        for a in range(min(t, cap), 0, -1):
            for rest in partitions(t-a, a):
                yield (a,) + rest

def compute_rows():
    b = {s: [0]*(max(rs)+1) for s in set.union(*sizes.values())}
    for t in range(max(rs)+1):
        need = sorted(set.union(*(sizes[r] for r in rs if r >= t)))
        slots = [
            [(s, b[s], fac[s] // fac[s-t+ell]) for s in need]
            for ell in range(t+1)
        ]
        tail_square_sum = 0
        for mu in partitions(t, t):
            ell = len(mu)
            h = [a + ell-i-1 for i, a in enumerate(mu)]
            hook, rem = divmod(prod(fac[v] for v in h),
                               prod(v-w for i, v in enumerate(h) for w in h[i+1:]))
            assert rem == 0
            f, rem = divmod(fac[t], hook)
            assert rem == 0
            tail_square_sum += f*f
            threshold = t + (mu[0] if mu else 0)
            offsets = [t+a-i for i, a in enumerate(mu, 1)]
            for s, row, falling in slots[ell]:
                if s < threshold:
                    continue
                v = falling
                for c in offsets:
                    v *= s-c
                dim, rem = divmod(v, hook)
                assert rem == 0
                row[t] += dim*dim
        assert tail_square_sum == fac[t]
    return b

b = compute_rows()
total_positive = total_orders = 0
for r in rs:
    for m in ms[r]:
        values = []
        for n in range(2*r, 4*r):
            A = sum(b[m-1][j]*b[n+1][r-j] for j in range(r+1))
            B = sum(b[m][j]*b[n][r-j] for j in range(r+1))
            values.append(A-B)
            if A < B:
                print("NEGATIVE (m,n,d,A,B,D):", m, n, m+n-r, A, B, A-B)
        c = []
        while values:
            c.append(values[0])
            values = [v-u for u, v in zip(values, values[1:])]
        assert c[-1] == fac[2*r] // fac[r]
        positive = sum(v > 0 for v in c)
        total_positive += positive
        total_orders += len(c)
        print(f"r={r} m={m} D(2r)={c[0]} positive={positive}/{len(c)}"
              f" min_Newton={min(c)} at_order={c.index(min(c))}")
        if min(c) < 0:
            print("Newton coefficients for root isolation:", c)
    print("omitted square at m=2r-1:", (comb(2*r-2, r-1)//r)**2)
print("Total strictly positive Newton coefficients:", total_positive, "/", total_orders)
```
