```python
from itertools import accumulate
from operator import add, sub

def one_minus(p, v):
    if v < len(p):
        p[v:] = map(sub, p[v:], p[:-v])

def qint_product(factors, d):
    p = [1] + [0] * d
    for v in factors:
        if v != 1:
            p = list(accumulate(p))
            one_minus(p, v)
    return p

def experiment(N, full):
    a, b = 2*N + 1, N + 1
    cells = [(a-j, int(j <= b)) for j in range(1, a+1)]
    cells += [(b-j, 0) for j in range(1, b+1)]
    L = [arm + 2*(leg+1) for arm, leg in cells]
    H = sum(v-1 for v in L)
    D = H + 2 if full else 2*N + 16

    for v in (N+1, b+1, a+3):
        L.remove(v)
    base = qint_product(L, D)
    # Six numerator and two remaining denominator q-integers per summand.
    for _ in range(4):
        base = list(accumulate(base))

    def LS(e):
        total = [0] * (D+1)
        for j in range(e+1):
            i = e-j
            p = base[:D+1-j]
            for v in (i+1, N-i+1, j+1, b-j+1, N+j+3, a-i+3):
                one_minus(p, v)
            for v in (N-i+j+3, N-i+j+1):
                for z in range(v, len(p)):
                    p[z] += p[z-v]
            total[j:] = map(add, total[j:], p)
        return total

    U, middle, last = (LS(e) for e in (N, N-1, N-2))
    V = list(map(add, middle, [0] + middle[:-1]))
    W = [0] + last[:-1]
    C = [u-v+w for u, v, w in zip(U, V, W)]

    # Independent product prediction from two-variable Cauchy extraction:
    # q^N [N+1][2][N+4]/[N+3] times prod_cells [arm+1+2*leg].
    factors = [arm+1+2*leg for arm, leg in cells]
    factors.remove(N+3)
    predicted = [0]*N + qint_product(factors + [N+1, 2, N+4], D-N)
    mismatch = next((d for d in range(D+1) if C[d] != predicted[d]), None)
    if mismatch is not None:
        print("Product mismatch (N,d,sum,product):",
              N, mismatch, C[mismatch], predicted[mismatch])

    negative = next((d for d, c in enumerate(C) if c < 0), None)
    if negative is not None:
        d = negative
        print("Candidate (N,d,U,V,W,V-U-W):", N, d, U[d], V[d], W[d], -C[d])
    if N in (2, 8):
        for d in (N-1, N, N+1):
            print("(N,d,U,V,W,V-U-W):", N, d, U[d], V[d], W[d], -C[d])
    if full:
        assert C[:H+1] == C[:H+1][::-1] and C[H+1:] == [0, 0]
    tested = C[:min(H,D)+1]
    return (len(tested), sum(x > 0 for x in tested), tested.count(0),
            sum(x < 0 for x in tested), int(mismatch is not None),
            max(-x for x in tested[N:min(H-N,D)+1]))

for label, Ns, full in (
    ("all degrees", range(2, 41), True),
    ("through d=2N+16", [*range(41, 97), 128, 256, 512], False),
):
    stats = [experiment(N, full) for N in Ns]
    print(label, "N range/count:", min(Ns), max(Ns), len(Ns))
    print("degrees, positive, zero, negative, product mismatches:",
          *(sum(row[i] for row in stats) for i in range(5)))
    print("largest V-U-W on tested predicted support:", max(row[5] for row in stats))
```
