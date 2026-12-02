```python
from math import prod
from sympy import factorint

D = {35: (35, 31, 9), 46: (42, 26, 20), 57: (51, 31, 13)}

def insert(basis, x):
    while x:
        i = x.bit_length() - 1
        if i not in basis:
            basis[i] = x
            return
        x ^= basis[i]

def parity(x):
    return x.bit_count() & 1

def local_class(n, p):
    assert n != 0
    v = 0
    while n % p == 0:
        n //= p
        v ^= 1
    if p == 2:
        return v | {1: 0, 7: 2, 5: 4, 3: 6}[n % 8]
    return v | (2 if pow(n % p, (p - 1) // 2, p) != 1 else 0)

def local_image(e, p):
    k = 3 if p == 2 else 2
    B = {}
    # Kummer coordinates are x-e[0], x-e[1]. At a root replace
    # the zero coordinate by the product of the other two differences.
    for i, t in enumerate(e):
        z = [t - r for r in e]
        z[i] = prod(z[j] for j in range(3) if j != i)
        insert(B, local_class(z[0], p) | (local_class(z[1], p) << k))

    def try_x(num, den):
        # (num/den-r) has the squareclass of (num-den*r)*den.
        z = [(num - den*r)*den for r in e]
        if 0 not in z:
            a, b, c = (local_class(t, p) for t in z)
            if a ^ b ^ c == 0:
                insert(B, a | (b << k))

    # Full rational 2-torsion gives local image dimension 2 at odd
    # primes and 3 at 2. Stop only when that dimension is attained.
    for den in (1, p*p, p**4):
        for m in range(1, 4*p + 1):
            try_x(m, den)
            try_x(-m, den)
            if len(B) == k:
                return k, list(B.values())
    for h in range(18):
        for r in e:
            for t in range(1, 4*p + 1):
                try_x(r + t*p**h, 1)
                try_x(r - t*p**h, 1)
                if len(B) == k:
                    return k, list(B.values())
    raise ArithmeticError(("incomplete local image", e, p, B))

def descent(s, ds):
    e = sorted(d*d for d in ds)
    S = sorted(set().union(*(factorint(e[j]-e[i]).keys()
                             for i in range(3) for j in range(i+1, 3)), {2}))
    g = [-1] + S
    h = len(g)
    rows = {}
    # At good odd primes the local image is precisely the unramified
    # classes, so both global coordinates are supported on {-1} union S.
    # Over R the ordered roots allow signs (+,+) or (+,-).
    insert(rows, 1)
    local_dims = []
    for p in S:
        k, B = local_image(e, p)
        local_dims.append((p, len(B)))
        col = [local_class(t, p) for t in g]
        col += [x << k for x in col]
        for dual in range(1, 1 << (2*k)):
            if all(parity(dual & b) == 0 for b in B):
                insert(rows, sum(parity(dual & x) << i
                                 for i, x in enumerate(col)))

    kernel = []
    for i in range(2*h):
        if i in rows:
            continue
        x = 1 << i
        for j in sorted(rows):
            x ^= parity(x & rows[j]) << j
        assert all(not parity(x & row) for row in rows.values())
        kernel.append(tuple(prod(t for j, t in enumerate(g)
                                 if x >> (offset+j) & 1) for offset in (0, h)))
    print("s =", s, "ordered roots =", e, "local dimensions =", local_dims)
    print("global columns =", 2*h, "constraint rank =", len(rows),
          "2-Selmer basis =", kernel, "rank upper bound =", len(kernel)-2,
          flush=True)

for s, ds in D.items():
    descent(s, ds)
```
