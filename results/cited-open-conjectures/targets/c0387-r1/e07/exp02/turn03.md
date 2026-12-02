```python
from functools import cache
from math import comb, factorial

@cache
def compositions(t, r):
    if r == 0:
        return int(t == 0)
    return comb(t-1, r-1) if t >= r else 0

@cache
def center_count(N, U, V):
    # Positive center coordinates sum to U; negative magnitudes sum to V.
    return sum(comb(N, r) * comb(N-r, s)
               * compositions(U, r) * compositions(V, s)
               for r in range(min(N, U)+1)
               for s in range(min(N-r, V)+1))

@cache
def leaf_count(a, b, U, R):
    # a leaves have access to all U positive center slots; b have none.
    count = (R+U+1)**a * (R+1)**b
    for r in range(min(a, R)+1):
        for s in range(min(b, R-r)+1):
            q = r+s
            if q:
                count += comb(a, r)*comb(b, s)*sum(
                    compositions(t, q)*(R-t+U+1)**(a-r)*(R-t+1)**(b-s)
                    for t in range(q, R+1))
    return count

@cache
def exact_gamma(p, a, N):
    d = p+N
    L = [0]*(d+1)
    for U in range(d+1):
        for V in range(d-U+1):
            n = center_count(N, U, V)
            if n:
                for k in range(U+V, d+1):
                    L[k] += n*leaf_count(a, p-a, U, k-U-V)
    h = [sum((-1)**j*comb(d+1, j)*L[k-j] for j in range(k+1))
         for k in range(d+1)]
    assert h == h[::-1] and h[0] == 1
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(comb(d-2*j, i-j)*g[j] for j in range(i)))
    return tuple(g)

@cache
def stirling(n, k):
    if not n or not k:
        return int(n == k)
    return k*stirling(n-1, k) + stirling(n-1, k-1)

families = samples = polynomials = 0
for p in range(1, 11):
    for a in range(p+1):
        values = [exact_gamma(p, a, N) for N in range(a+3)]
        for N, g in enumerate(values):
            top = (p+min(a, N))//2
            assert all(x > 0 for x in g[:top+1]) and not any(g[top+1:])
        columns = []
        for i in range((p+a)//2+1):
            diffs = [g[i] if i < len(g) else 0 for g in values]
            coeff = []
            for r in range(a+3):
                c, rem = divmod(diffs[0], factorial(r))
                assert rem == 0 and c >= 0
                coeff.append(c)
                diffs = [v-u for u, v in zip(diffs, diffs[1:])]
            deg = min(i, a)
            lead = (stirling(a+1, i+1) if i <= a
                    else exact_gamma(p-a, 0, 0)[i-a])
            assert coeff[deg] == lead > 0 and not any(coeff[deg+1:]), (p, a, i, coeff)
            columns.append(tuple(coeff[:deg+1]))
        if (p, a) in {(3, 1), (6, 3), (9, 3)}:
            print("p, a =", (p, a), "coefficients of (N)_r for successive gamma_i:", columns)
        families += 1
        samples += len(values)
        polynomials += len(columns)
print("families, exact Ehrhart profiles, gamma coefficient polynomials checked:",
      families, samples, polynomials)
```
