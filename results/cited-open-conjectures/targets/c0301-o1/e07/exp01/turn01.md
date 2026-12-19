```python
N, n, k = 48, 5, 7
m, M = 2*n - 1, 2*(n+k)

def unrestricted():
    a = [1] + [0]*N
    for i in range(1, N+1):
        for _ in range(n if i % 2 == 0 else n-1):
            for t in range(i, N+1):
                a[t] += a[t-i]
    return a

# Each partial frequency assignment extends uniquely by zero on unvisited
# positive vertices, so this bound prevents carries between packed coefficients.
U = unrestricted()
bits = max(U).bit_length()
digit = (1 << bits) - 1
mask = (1 << (bits*(N+1))) - 1

def path_counts(labels):
    dp = {(0,)*(m-1): 1}
    for d in range((N+m-1)//2 + 1):
        for r in range(m):                 # colour c = r+1, part size i = 2d-r
            i = 2*d-r
            if i == -1:
                fixed = labels[(r+1)//2]
            elif i == 0:
                fixed = labels[0] if r == 0 else labels[-1] if r == m-1 else 0
            else:
                fixed = None if 1 <= i <= N else 0
            nxt = {}
            for state, poly in dp.items():
                # Old diagonal heights are at the front; new ones are appended.
                # Missing vertices have height zero, not a propagated height.
                base = 0 if r == 0 or i < -1 else max(state[0], state[-1])
                prefix = state if r == 0 else state[1:]
                if fixed is not None:
                    h = base + fixed
                    if h <= k:
                        key = prefix if r == m-1 else prefix + (h,)
                        nxt[key] = nxt.get(key, 0) + poly
                else:
                    shifted = poly
                    for f in range(min(k-base, N//i)+1):
                        key = prefix if r == m-1 else prefix + (base+f,)
                        nxt[key] = nxt.get(key, 0) + shifted
                        shifted = (shifted << (bits*i)) & mask
                        if not shifted:
                            break
            dp = nxt
    # Every remaining diagonal has only zero frequencies, so no path can
    # first exceed k there. Heights were tested at every visited vertex.
    packed = sum(dp.values())
    a = [(packed >> (bits*t)) & digit for t in range(N+1)]
    assert a[0] == 1 and all(x <= y for x, y in zip(a, U))
    return a

def displayed_product(labels):
    a = [1] + [0]*N

    def numerator(j):
        for t in range(N, j-1, -1):
            a[t] -= a[t-j]

    for j in range(1, N+1):
        for _ in range(n-1 + int(j % 2 == 0)):
            for t in range(j, N+1):
                a[t] += a[t-j]
    for j in range(M, N+1, M):
        for _ in range(n):
            numerator(j)

    lam = [sum(labels[i:]) for i in range(n+1)]
    midpoint = []
    for i in range(1, n+1):
        for j in range(i+1, n+1):
            for kind, s in (("difference", lam[i]-lam[j]-i+j),
                            ("sum", lam[i]+lam[j]+2*n-i-j+1)):
                assert 0 < s < M
                if 2*s == M:
                    midpoint.append((kind, i, j))
                for start in (s, M-s):     # both factors, even at the midpoint
                    for t in range(start, N+1, M):
                        numerator(t)
    return a, midpoint

def euler_from_counts(a):
    # q F'/F = sum b[t] q^t, with b[t] = sum_{d|t} d*e[d].
    b, e = [0]*(N+1), [0]*(N+1)
    for t in range(1, N+1):
        b[t] = t*a[t] - sum(b[j]*a[t-j] for j in range(1, t))
        v = b[t] - sum(j*e[j] for j in range(1, t) if t % j == 0)
        e[t], remainder = divmod(v, t)
        assert remainder == 0
    return e

for labels in ((1,2,1,1,1,1), (1,1,2,1,1,1)):
    F = path_counts(labels)
    P, midpoint = displayed_product(labels)
    e = euler_from_counts(F)
    print("boundary:", labels, "midpoint theta arguments:", midpoint)
    print("coefficient mismatches (degree, path, product):",
          [(t, F[t], P[t]) for t in range(N+1) if F[t] != P[t]])
    print("path counts at 12,24,36,48:", F[12::12])
    print("path Euler blocks:", e[1:M+1], e[M+1:])
    print("period mismatches (r, e_r, e_(r+24)):",
          [(r, e[r], e[r+M]) for r in range(1, N-M+1) if e[r] != e[r+M]],
          flush=True)
```
