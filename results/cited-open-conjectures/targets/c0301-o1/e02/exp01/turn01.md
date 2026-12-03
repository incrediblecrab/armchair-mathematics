```python
from itertools import combinations

def path_counts(b, N):
    k = sum(b)
    # Pack coefficients in slots wider than the number of unrestricted
    # seven-coloured compositions of any d <= N (7*8**(d-1) for d > 0).
    width = 3*N + 1
    mask = (1 << (width*(N+1))) - 1
    dp = {(0,)*7: 1}
    for s in range((N+6)//2 + 1):
        for c in range(1, 8):
            i = 2*s + 1 - c
            if i == -1:
                lo = hi = b[c//2]
            elif i == 0:
                lo = hi = b[0] if c == 1 else b[4] if c == 7 else 0
            elif 1 <= i <= N:
                lo, hi = 0, min(k, N//i)
            else:
                lo = hi = 0
            nxt = {}
            for h, poly in dp.items():
                # Predecessors are on diagonals s and s-1 of row c-1.
                # A nonexistent vertex has height zero, not an inherited height.
                base = 0 if c == 1 or i < -1 else max(h[c-2], h[6])
                for f in range(lo, min(hi, k-base) + 1):
                    p = (poly << (width*i*f)) & mask if f and i > 0 else poly
                    if not p:
                        break
                    if c < 7:
                        key = h[:c-1] + (base+f,) + h[c:6] + (h[c-1],)
                    else:
                        key = h[:6] + (0,)
                    nxt[key] = nxt.get(key, 0) + p
            dp = nxt
    total = sum(dp.values())
    digit = (1 << width) - 1
    return [(total >> (width*d)) & digit for d in range(N+1)]

def product_counts(b, N):
    M = 2*sum(b) + 8
    lam = [None] + [sum(b[i:]) for i in range(1, 5)]
    args = []
    for i, j in combinations(range(1, 5), 2):
        args.extend((lam[i]-lam[j]-i+j, lam[i]+lam[j]+9-i-j))
    assert all(0 < a < M for a in args)
    p = [1] + [0]*N
    for d in range(1, N+1):
        e = 3 + int(d % 2 == 0) - 4*int(d % M == 0)
        for a in args:
            e -= int((d-a) % M == 0) + int((d+a) % M == 0)
        for _ in range(max(e, 0)):
            for j in range(d, N+1):
                p[j] += p[j-d]
        for _ in range(max(-e, 0)):
            for j in range(N, d-1, -1):
                p[j] -= p[j-d]
    return sorted(min(a, M-a) for a in args), p

def euler(p):
    # qF'/F has coefficient sum_{j|d} j*e_j at degree d.
    logder, ex = [0], [0]
    for d in range(1, len(p)):
        g = d*p[d] - sum(logder[j]*p[d-j] for j in range(1, d))
        logder.append(g)
        v, rem = divmod(g - sum(j*ex[j] for j in range(1, d) if d % j == 0), d)
        assert rem == 0
        ex.append(v)
    return ex

for t in range(4):
    M = 2*t+12
    N = 36 if t == 0 else 2*M
    A, B = (0,0,t,2,0), (1,0,t,1,0)
    argsA, R = product_counts(A, N)
    argsB, S = product_counts(B, N)
    assert argsA == argsB and R == S
    X, Y = path_counts(A, N), path_counts(B, N)
    bad = [d for d in range(N+1) if not X[d] == Y[d] == R[d]]
    print("t, M, cutoff:", t, M, N, "folded arguments:", argsA)
    print("period endpoints (degree, A, B, RHS):",
          [(d, X[d], Y[d], R[d]) for d in range(M, N+1, M)])
    for name, p in (("A", X), ("B", Y)):
        e = euler(p)
        print(name, "first Euler block:", e[1:M+1], "unequal pairs:",
              [(d, e[d], e[d+M]) for d in range(1, N-M+1) if e[d] != e[d+M]])
    if bad:
        d = bad[0]
        print("FIRST MISMATCH: boundaries, degree, A, B, RHS:", A, B, d, X[d], Y[d], R[d], flush=True)
        break
    print("All coefficients agree in degrees 0 through", N, flush=True)
```
