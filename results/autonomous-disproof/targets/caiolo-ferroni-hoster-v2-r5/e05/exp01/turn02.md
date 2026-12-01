```python
from functools import cache

@cache
def partitions(n):
    if n == 0:
        return ((),)
    bit = 1 << (n - 1)
    out = []
    for p in partitions(n - 1):
        out.append(p + (bit,))
        for i, block in enumerate(p):
            out.append(p[:i] + (block | bit,) + p[i+1:])
    return tuple(out)

def kernel_values(n, a):
    r = n - 2
    shore = (1 << a) - 1

    def flat_type(p):
        k = len(p)
        if k == 1:
            return (r, 0)
        pure = a != 0 and all((v & shore) in (0, v) for v in p)
        if k == 2:
            return (r - 1, 0) if pure else None
        if k == 3 and pure:
            return None
        return (n - k, sum((v & shore) == v for v in p) if pure else -1)

    reps = {}
    for p in partitions(n):
        t = flat_type(p)
        if t is not None:
            reps.setdefault(t, p)
    types = sorted(reps)
    index = {t: i for i,t in enumerate(types)}
    ranks = [t[0] for t in types]
    N = len(types)

    # Z[i,j] counts actual coarsenings of one representative. A mixed
    # block stays mixed; for a pure partition only the two block counts matter.
    Z = [[0] * N for _ in types]
    for i, t in enumerate(types):
        p = reps[t]
        unions = [0] * (1 << len(p))
        for mask in range(1, len(unions)):
            bit = mask & -mask
            unions[mask] = unions[mask ^ bit] | p[bit.bit_length() - 1]
        for grouping in partitions(len(p)):
            u = flat_type(tuple(unions[v] for v in grouping))
            if u is not None:
                Z[i][index[u]] += 1
        assert Z[i][i] == 1 and not any(Z[i][:i])

    mu = [[0] * N for _ in types]
    for i in range(N):
        mu[i][i] = 1
        for j in range(i+1, N):
            mu[i][j] = -sum(mu[i][k] * Z[k][j] for k in range(i, j))

    values = {}
    for x in [0, *range(2, r+1)]:
        H = [0] * N
        H[-1] = 1
        for i in reversed(range(N-1)):
            for j in range(i+1, N):
                if not Z[i][j]:
                    continue
                # chi^rev = mu^rev * zeta, then sign twist and divide by x-1.
                v = (-1)**(ranks[j]-ranks[i]) * sum(
                    mu[i][k] * x**(ranks[k]-ranks[i]) * Z[k][j]
                    for k in range(i, j+1))
                q, rem = divmod(v, x-1)
                assert rem == 0
                H[i] += q * H[j]
        values[x] = H[0]
    return values, N

data = {
    8: ((8028,131513,164532),
        [(-720,-11498,-14424),(-120,-2554,-3837),
         (-48,-1136,-1851),(-36,-877,-1464)],35),
    9: ((69264,2131350,6091614,1249920),
        [(-5040,-147518,-416724,-85680),(-720,-27640,-92145,-21420),
         (-240,-10250,-36975,-9180),(-144,-6408,-23913,-6120)],56)
}
for n, (base, rows, limit) in data.items():
    r = n-2
    for a in range(5):
        row = rows[a-1] if a else (0,)*len(base)
        g = tuple(b+c for b,c in zip(base,row))
        values, N = kernel_values(n,a)
        assert all(v == sum(c*x**j*(1+x)**(r-1-2*j) for j,c in enumerate(g))
                   for x,v in values.items())
        print("kernel identity verified:", (n,a), "types:", N, "distinct evaluations:", len(values))

    # These vertices cover the entire real count simplex and the lone singleton.
    vertices = [base] + [tuple(b+m*c for b,c in zip(base,row))
                         for m,row in zip([1,limit,limit,limit],rows)]
    d = len(base)-1
    print("n =", n, "vertex order: empty, singleton, all size 2, all size 3, all size 4")
    print("constant:", [g[0] for g in vertices])
    print("leading:", [g[-1] for g in vertices])
    if d == 3:
        print("G(-1):", [sum((-1)**j*c for j,c in enumerate(g)) for g in vertices])
    print("4^d G(-1/4):", [sum((-1)**j * 4**(d-j) * c for j,c in enumerate(g))
                              for g in vertices])
```
