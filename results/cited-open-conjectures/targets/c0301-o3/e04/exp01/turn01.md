```python
from collections import defaultdict
from itertools import combinations

N, n, k = 72, 5, 4
M = 2 * (n + k)
profiles = {"A": (2, 0, 0, 2, 0, 0), "B": (0, 3, 0, 0, 0, 1)}

# Bound every intermediate coefficient by the unrestricted coloured count.
upper = [1] + [0] * N
for i in range(1, N + 1):
    for _ in range(4 if i % 2 else 5):
        for d in range(i, N + 1):
            upper[d] += upper[d - i]
bits = max(upper).bit_length()
digit = (1 << bits) - 1
mask = (1 << (bits * (N + 1))) - 1

def array_counts(K):
    boundary = (K[0], K[1], 0, K[2], 0, K[3], 0, K[4], K[5])
    dp = {(0,) * 8: 1}
    # At (x,c), size i=2*x-c+1. The two predecessors in row c-1
    # are on diagonals x-1 and x. A nine-row path moves at most 8 sizes.
    for x in range((N + 16) // 2 + 1):
        for c in range(1, 10):
            i = 2 * x - c + 1
            out = defaultdict(int)
            for s, poly in dp.items():
                base = 0 if c == 1 or i < -1 else max(s[c-2], s[c-1])
                if i < -1 or i > N:
                    lo = hi = 0
                elif i <= 0:
                    lo = hi = boundary[c-1]
                else:
                    lo, hi = 0, min(k - base, N // i)
                for f in range(lo, hi + 1):
                    h = base + f
                    if h > k:
                        continue
                    p = (poly << (bits * max(i, 0) * f)) & mask
                    if not p:
                        break
                    if c == 1:
                        t = (h,) + s
                    elif c == 9:
                        t = s[:8]
                    else:
                        t = s[:c-1] + (h,) + s[c:]
                    out[t] += p
            dp = out
    total = sum(dp.values())
    return [(total >> (bits * d)) & digit for d in range(N + 1)]

def product_counts(K):
    L = [sum(K[i:]) for i in range(1, n + 1)]
    block = [n - 1 + int(d % 2 == 0) - n * int(d == M)
             for d in range(1, M + 1)]
    for i, j in combinations(range(n), 2):
        for r in (L[i] - L[j] + j - i, L[i] + L[j] + 2*n - i - j - 1):
            assert 0 < r < M
            block[r-1] -= 1
            block[M-r-1] -= 1
    a = [1] + [0] * N
    for d in range(1, N + 1):
        e = block[(d-1) % M]
        for _ in range(abs(e)):
            if e > 0:
                for j in range(d, N + 1):
                    a[j] += a[j-d]
            else:
                for j in range(N, d - 1, -1):
                    a[j] -= a[j-d]
    return block, a

def recover_euler(a):
    assert a[0] == 1
    b, e = [0], [0]
    for m in range(1, len(a)):
        b.append(m*a[m] - sum(b[j]*a[m-j] for j in range(1, m)))
        v = b[m] - sum(d*e[d] for d in range(1, m) if m % d == 0)
        q, rem = divmod(v, m)
        assert rem == 0
        e.append(q)
    return e

arrays, products = {}, {}
for name, K in profiles.items():
    a = arrays[name] = array_counts(K)
    block, p = products[name] = product_counts(K)
    e = recover_euler(a)
    print(name, K, "product block:", block)
    print("first array/product mismatch (degree,array,product):",
          next(((d, a[d], p[d]) for d in range(N+1) if a[d] != p[d]), None))
    print("degree,array,product:", [(d, a[d], p[d]) for d in range(M, N+1, M)])
    print("array Euler first block:", e[1:M+1])
    print("array Euler period failures (r,e_r,e_{r+18}):",
          [(r, e[r], e[r+M]) for r in range(1, N-M+1) if e[r] != e[r+M]])
print("identical product blocks:", products["A"][0] == products["B"][0])
print("A/B mismatch degrees:", [d for d in range(N+1) if arrays["A"][d] != arrays["B"][d]])
```
