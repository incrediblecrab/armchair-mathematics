```python
from functools import cache
from itertools import combinations_with_replacement

def path_counter(n, k, D):
    m = 2*n - 1
    J = (D + m - 1)//2
    profiles = list(combinations_with_replacement(range(k+1), m-1))
    zero = (0,)*(m-1)

    # Pack polynomial coefficients into digits. Unrestricted n-coloured
    # partitions bound every coefficient of every partial completion.
    U = [1] + [0]*D
    for i in range(1, D+1):
        for _ in range(n):
            for d in range(i, D+1):
                U[d] += U[d-i]
    bits = max(U).bit_length()
    digit = (1 << bits) - 1
    mask = (1 << (bits*(D+1))) - 1

    def segment(start, stop, wall, tail, seeds):
        @cache
        def visit(p, front):
            if p == stop*m:
                return tail[front]
            j, r = divmod(p, m)  # row c = r+1
            i = 2*j-r
            # At row r>0, the frontier contains new rows 0..r-1
            # followed by the preceding diagonal's rows r-1..m-2.
            base = max(front[r-1], front[r]) if r else 0
            if i < -1:
                lo = hi = step = 0  # no vertex
            elif i <= 0:
                lo = hi = base + wall[r]
                step = 0
            else:
                lo, hi, step = base, min(k, base + D//i), bits*i
            total = 0
            for h in range(lo, min(hi, k)+1):
                if r == m-1:
                    nxt = front[:r]  # last row cannot be a predecessor
                elif r == 0:
                    nxt = (h,) + front
                else:
                    nxt = front[:r] + (h,) + front[r+1:]
                total += visit(p+1, nxt) << ((h-lo)*step)
            return total & mask

        table = {s: visit(start*m, s) for s in seeds}
        visit.cache_clear()
        return table

    # Beyond J every frequency is zero through degree D, so no path
    # maximum can increase. Diagonals j>=n are common to every boundary.
    tail = dict.fromkeys(profiles, 1)
    for j in range(J, n-1, -1):
        tail = segment(j, j+1, None, tail, profiles)

    def count(b):
        wall = tuple(b[0] if r == 0 else b[-1] if r == m-1
                     else b[(r+1)//2] if r % 2 else 0 for r in range(m))
        packed = segment(0, n, wall, tail, [zero])[zero]
        return tuple((packed >> (bits*d)) & digit for d in range(D+1))
    return count

def displayed_product(b, D):
    n = len(b)-1
    M = 2*(n+sum(b))
    L = [0] + [sum(b[i:]) for i in range(1, n+1)]
    a = [1] + [0]*D

    def multiply(d):
        for t in range(D, d-1, -1):
            a[t] -= a[t-d]

    for d in range(1, D+1):
        for _ in range(n-1 + int(d % 2 == 0)):
            for t in range(d, D+1):
                a[t] += a[t-d]
    for d in range(M, D+1, M):
        for _ in range(n):
            multiply(d)
    for i in range(1, n+1):
        for j in range(i+1, n+1):
            for v in (L[i]-L[j]-i+j, L[i]+L[j]+2*n-i-j+1):
                assert 0 < v < M
                for start in (v, M-v):  # both factors, even at the midpoint
                    for d in range(start, D+1, M):
                        multiply(d)
    return tuple(a)

def euler_from_counts(a):
    assert a[0] == 1
    # g[d] = [q^d] qF'/F = sum_{t|d} t e[t].
    g, e = [0], [0]
    for d in range(1, len(a)):
        g.append(d*a[d] - sum(g[t]*a[d-t] for t in range(1, d)))
        v = g[d] - sum(t*e[t] for t in range(1, d) if d % t == 0)
        assert v % d == 0
        e.append(v//d)
    return tuple(e)

def run(boundaries, D):
    n, k = len(boundaries[0])-1, sum(boundaries[0])
    M = 2*(n+k)
    count = path_counter(n, k, D)
    results, coeff_bad, period_bad = {}, [], []
    for b in boundaries:
        a = count(b)
        rhs = displayed_product(b, D)
        e = euler_from_counts(a)
        results[b] = a
        coeff_bad.extend((d, b, x, y) for d, (x, y) in enumerate(zip(a, rhs)) if x != y)
        period_bad.extend((r, b, e[r], e[r+M]) for r in range(1, D-M+1) if e[r] != e[r+M])
        if len(boundaries) == 1 or b == (0,1,0,0,2,0):
            print("checkpoint", b, "coefficients at multiples of M:", a[M::M],
                  "first Euler block:", e[1:M+1], flush=True)
    print("n,k,M,D,boundaries:", (n,k,M,D,len(results)),
          "positive-degree comparisons:", len(results)*D,
          "coefficient mismatches:", len(coeff_bad), "first:", min(coeff_bad, default=None),
          "period comparisons:", len(results)*(D-M),
          "period mismatches:", len(period_bad), "first:", min(period_bad, default=None),
          flush=True)
    if len(results) > 1:
        print("sums of path counts over all boundaries at M,2M,3M:",
              tuple(sum(a[d] for a in results.values()) for d in range(M, D+1, M)),
              "degree-48 extrema (count,boundary):",
              min((a[D], b) for b,a in results.items()),
              max((a[D], b) for b,a in results.items()), flush=True)

run([(1,1,1,1)], 42)
run([(0,1,1,2,1)], 36)
boundaries = [tuple(s.count(i) for i in range(6))
              for s in combinations_with_replacement(range(6), 3)]
assert len(set(boundaries)) == 56
run(boundaries, 48)
```
