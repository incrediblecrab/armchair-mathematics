```python
from math import factorial, gcd, prod
from hashlib import sha256

def value(r, J, t):
    C = [prod(h + (n + 1 - h)*t for h in range(1, n + 1))
         for n in range(r + J[-1])]
    A = [[C[i+j] for j in J] for i in range(r)]
    scale = 1
    for _ in range(2):
        for i, row in enumerate(A):
            g = gcd(*row)
            if not g:
                return 0
            if g > 1:
                scale *= g
                A[i] = [x//g for x in row]
        A = [list(col) for col in zip(*A)]

    prev = 1
    for s in range(r-1):
        if not A[s][s]:
            k = next((k for k in range(s+1, r) if A[k][s]), None)
            if k is None:
                return 0
            A[s], A[k] = A[k], A[s]
            scale = -scale
        row = A[s]
        pivot = row[s]
        for i in range(s+1, r):
            other = A[i]
            x = other[s]
            for j in range(s+1, r):
                other[j], rem = divmod(pivot*other[j] - x*row[j], prev)
                assert rem == 0
        prev = pivot
    return scale*A[-1][-1]

def interpolate(values):
    dif = values[:]
    newton = []
    fac = 1
    while dif:
        q, rem = divmod(dif[0], fac)
        assert rem == 0
        newton.append(q)
        fac *= len(newton)
        dif = [b-a for a, b in zip(dif, dif[1:])]
    c = [newton[-1]]
    for j in reversed(range(len(newton)-1)):
        c = ([newton[j] - j*c[0]]
             + [c[i-1] - j*c[i] for i in range(1, len(c))]
             + [c[-1]])
    return c

def horner(c, t):
    y = 0
    for x in reversed(c):
        y = y*t + x
    return y

prime = 1_000_000_007
# Independent checks from the truncated determinant jets: (m_0, m_8) mod prime.
checks = {
    16: [(893638573, 797660369), (587506913, 208329045), (3484464, 120151775)],
    20: [(855815014, 279322282), (28688086, 845481823), (164111405, 288396824)],
    24: [(940559600, 21874074), (34368433, 265412787), (554736275, 668837669)],
}

for r in (16, 20, 24):
    I = list(range(r))
    J = [u + u*u//(r-1) for u in I]
    D = sum(I) + sum(J)
    values = [value(r, J, t) for t in range(D+1)]
    c = interpolate(values)
    assert len(c) == D+1 and all(horner(c, t) == y for t, y in enumerate(values))
    assert c == c[::-1]
    assert c[0] == prod(map(factorial, J))*prod(y-x for i,x in enumerate(J) for y in J[i+1:])

    modes = []
    for v, expected in zip((1, 2, 4), checks[r]):
        w = [ck*v**(D-k) for k, ck in enumerate(c)]
        assert (sum(w) % prime, sum(x*(2*k-D)**8 for k,x in enumerate(w)) % prime) == expected
        peak = max(w)
        modes.append([k for k,x in enumerate(w) if x == peak])

    neg = [k for k,x in enumerate(c) if x < 0]
    print("r,D:", r, D, "counts(-,0,+):", (len(neg), c.count(0), sum(x>0 for x in c)),
          "strict increase to midpoint:", all(c[k]<c[k+1] for k in range(D//2)),
          "tilted modes at v=1,2,4:", modes,
          "central coefficient mod 1000000007:", c[D//2] % prime,
          "sha256(decimal coefficients joined by commas):",
          sha256(",".join(map(str,c)).encode("ascii")).hexdigest(), flush=True)
    if neg:
        k = neg[0]
        print("COUNTEREXAMPLE I,J,k,c_k:", I, J, k, c[k], flush=True)
```
