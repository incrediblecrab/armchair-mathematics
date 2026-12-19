```python
from itertools import permutations, combinations

N, K, M = 96, 8, 24
orders = list(permutations((1, 2, 3)))

# Pack polynomial coefficients in reverse degree order: multiplication by q^i
# is a right shift, which also truncates. Bound each lane by ignoring all paths.
free = [1] + [0] * N
for i in range(1, N + 1):
    for _ in range(3 + (i % 2 == 0)):
        for d in range(i, N + 1):
            free[d] += free[d - i]
W = max(free).bit_length()
mask = (1 << W) - 1

def diagonal(dp, t, boundary):
    # Row r on diagonal t has index i=2t+r-1. Its predecessors are
    # row r-1 on diagonal t (i-1) and on the already processed t+1 (i+1).
    dp = {s << 4: p for s, p in dp.items()}
    for j in range(7):                  # j = r-1
        i = 2*t + j
        sh = 4*j
        if i == -1:
            fixed = boundary[(j+1)//2]
        elif i == 0:
            fixed = boundary[0] if j == 0 else boundary[4] if j == 6 else 0
        else:
            fixed = 0
        out = {}
        for s, p in dp.items():
            old = (s >> sh) & 15
            rest = s - (old << sh)
            base = max(old, (s >> (sh-4)) & 15) if j else 0
            if i <= 0:
                h = 0 if i < -1 else base + fixed
                if h <= K:
                    key = rest if j == 6 else rest + (h << sh)
                    out[key] = out.get(key, 0) + p
            elif j == 6:
                total = p
                for _ in range(K - base):
                    p >>= W*i
                    if not p:
                        break
                    total += p
                out[rest] = out.get(rest, 0) + total
            else:
                key = rest + (base << sh)
                for h in range(base, K+1):
                    out[key] = out.get(key, 0) + p
                    p >>= W*i
                    if not p:
                        break
                    key += 1 << sh
        dp = out
    return dp

def product(boundary):
    lam = [sum(boundary[i:]) for i in range(1, 5)]
    theta = [0] * M
    for i, j in combinations(range(4), 2):
        for e in (lam[i]-lam[j]+j-i, lam[i]+lam[j]+7-i-j):
            assert 0 < e < M
            theta[e] += 1
            theta[M-e] += 1            # deliberately also executed for e=12
    a = [1] + [0] * N
    for i in range(1, N+1):
        exponent = theta[i % M] + 4*(i % M == 0) - 3 - (i % 2 == 0)
        for _ in range(max(0, exponent)):
            for d in range(N, i-1, -1):
                a[d] -= a[d-i]
        for _ in range(max(0, -exponent)):
            for d in range(i, N+1):
                a[d] += a[d-i]
    return a, theta[12]

shared = {0: 1 << (N*W)}
for t in range(N//2, -1, -1):
    shared = diagonal(shared, t, (1, 0, 0, 0, 1))

results = {}
for order in orders:
    boundary = (1,) + order + (1,)
    dp = shared
    for t in (-1, -2, -3):
        dp = diagonal(dp, t, boundary)
    packed = sum(dp.values())
    lhs = [(packed >> ((N-d)*W)) & mask for d in range(N+1)]
    rhs, theta12 = product(boundary)
    bad = [d for d in range(N+1) if lhs[d] != rhs[d]]
    print(boundary, "matched", N+1-len(bad), "of", N+1,
          "first mismatch (degree,array,product)",
          (bad[0], lhs[bad[0]], rhs[bad[0]]) if bad else None,
          "theta multiplicity at 12", theta12,
          "array at 24,48,72,96", lhs[24::24], flush=True)
    results[order] = lhs

for a, b in combinations([o for o in orders if o < o[::-1]], 2):
    d = next((d for d in range(N+1) if results[a][d] != results[b][d]), None)
    print("first order effect", a, b,
          (d, results[a][d], results[b][d]) if d is not None else None)
```
