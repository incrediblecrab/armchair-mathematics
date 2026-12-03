```python
from math import comb, factorial, prod

# Close the finite prefix left by the n >= 2d Newton certificates,
# keeping exactly the same 26 (d,m) pairs.
cases = [(d, m) for d in range(20, 33) for m in (d//2, 3*d//4)]
J = max(d for d, m in cases)
R = 2*J
fac = [factorial(s) for s in range(R+1)]
H = [[0]*(J+1) for s in range(R+1)]

def partitions(s, cap):
    if s == 0:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for rest in partitions(s-a, a):
            yield (a,) + rest

for j in range(J+1):
    for mu in partitions(j, j):
        width = mu[0] if mu else 0
        heights = [sum(a > c for a in mu) for c in range(width)]
        lower_hooks = prod(a-c+heights[c]-i-1 for i, a in enumerate(mu)
                           for c in range(a))
        offsets = [h-c for c, h in enumerate(heights)]
        # Include (w,mu) only when it is a partition; no interpolation here.
        for w in range(width, R-j+1):
            s = w+j
            hooks = lower_hooks * fac[w-width] * prod(w+c for c in offsets)
            f, rem = divmod(fac[s], hooks)
            assert rem == 0
            H[s][j] += f*f

for s in range(1, J+1):
    assert sum(H[s]) == fac[s]
    assert sum(H[s][max(0,s-2):]) == comb(2*s, s)//(s+1)

counts = dict(below_support=0, bottom_tie=0, positive=0, other_tie=0, negative=0)
min_positive = None
failures = []
informative_gaps = []
for d, m in cases:
    for n in range(m, 2*d):
        t = m+n-d
        B = sum(H[m][i]*H[n][d-i] for i in range(d+1))
        A = sum(H[m-1][i]*H[n+1][d-i] for i in range(d+1))
        if t < 2:
            assert A == B == 0
            key = "below_support"
        elif t == 2:
            assert A == B == 1
            key = "bottom_tie"
        elif A > B:
            key = "positive"
            if min_positive is None or (A-B)*min_positive[-1] < (min_positive[-2]-min_positive[-1])*B:
                min_positive = (d, m, n, t, A, B)
        else:
            key = "negative" if A < B else "other_tie"
            failures.append((d, m, n, t, A, B))
        counts[key] += 1
        T0, T1 = H[n][d], (m-1)**2 * H[n][d-1]
        if T0+T1:
            informative_gaps.append(T0-T1)

print("Prefix sizes and signs:", sum(counts.values()), counts)
print("Smallest strictly positive prefix D/B at (d,m,n,t,A,B):", min_positive)
print("Non-forced ties or counterexamples:", failures[:5])
print("Prefix points with T0+T1>0; of these with T0<T1:",
      len(informative_gaps), sum(g < 0 for g in informative_gaps))
```
