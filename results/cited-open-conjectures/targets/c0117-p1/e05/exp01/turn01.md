```python
from math import comb, factorial
from operator import mul, sub
from time import monotonic

R, N, M = 128, 256, 255
started = monotonic()

def exact(a, b):
    q, rem = divmod(a, b)
    assert rem == 0
    return q

# Actual short rows. B[i] = 4^i (i!)^2 a_i in Bornemann (35);
# U[s] = (s!)^2 [x^s] f_l(x) counts permutations with LIS <= l.
fac = [factorial(s) for s in range(M + 1)]
C = [[comb(s, i)**2 for i in range(s + 1)] for s in range(M + 1)]
Q = [[0] * (R + 1) for _ in range(M + 1)]
prev = [1] + [0] * M
for l in range(1, M + 1):
    U = fac[:]
    B = [0] * (M + 1)
    if l < M:
        B[l + 1] = l + 1
    for s in range(l + 1, M + 1):
        cs = C[s]
        if s > l + 1:
            v = sum(i * (3*(s-1-i) + 1) * cs[i] * B[i] * B[s-i]
                    for i in range(l + 1, s-l))
            B[s] = exact(2*v - 2*s*s*(2*s-3)*B[s-1],
                         s*((s-1)**2-l*l))
        U[s] = exact(s*s*U[s-1] -
                     sum(cs[i]*B[i]*U[s-i] for i in range(l + 1, s + 1)), s)
    if l == 2:
        assert all(U[s] == comb(2*s, s)//(s+1) for s in range(M + 1))
    for s in range(l, min(M, l + R) + 1):
        Q[s][s-l] = U[s] - prev[s]
        assert Q[s][s-l] > 0
    prev = U
assert Q[4][:4] == [1, 9, 13, 1]
assert all(sum(Q[s]) == fac[s] for s in range(1, R + 2))

# F_0 = 1/(1-z). The two extra zero entries implement k<0 at k=0,1.
old = [0] * (R + 3)
f = [1] * (R + 1) + [0, 0]
long = []
for s in range(N + 2*R + 1):
    if 1 <= s <= M:
        h = min(R, (s+1)//2)
        assert f[:h+1] == Q[s][:h+1]
    if s >= N:
        long.append(f[:R+1])
    old, f = f, [f[k] + (2*s-1)*f[k-1] + f[k-2] - s*s*old[k-2]
                 for k in range(R + 1)] + [0, 0]

def sweep(first):
    rays = coeffs = negatives = zeros = shifted = maxshift = 0
    minimum = closest = None
    for r in range(first, 1, -1):
        L = 2*r
        rev = [row[r::-1] for row in long[:L+1]]
        # previous[t] = [z^r] Q_{m-1} Q_{256+t}; initially Q_1=1.
        previous = [v[0] for v in rev]
        top = exact(factorial(L), factorial(r))
        for m in range(2, L):
            short = Q[m][:min(r+1, m)]
            current = [sum(map(mul, short, v)) for v in rev]
            vals = list(map(sub, previous[1:], current))
            h0, rhs = vals[0], current[0]
            if min(vals) < 0:
                t = next(i for i, h in enumerate(vals) if h < 0)
                print("NEGATIVE FULL COEFFICIENT: r,m,n,d,left,right =",
                      r, m, N+t, m+N+t-r, previous[t+1], current[t], flush=True)
                return
            previous = current
            if closest is None or h0*closest[1] < closest[0]*rhs:
                closest = (h0, rhs, r, m)
            c = []
            while vals:
                c.append(vals[0])
                vals = list(map(sub, vals[1:], vals))
            assert len(c) == L and c[-1] == top
            rays += 1
            coeffs += L
            zeros += c.count(0)
            lo = min(c)
            if minimum is None or lo < minimum[0]:
                minimum = (lo, r, m, c.index(lo))
            if r == 2 or (r == 128 and m == 255):
                print("example (r,m), H(0), last Newton coefficient:",
                      (r,m), h0, c[-1], flush=True)
                if r == 2:
                    print("all Newton coefficients:", c)
            if lo < 0:
                negatives += sum(x < 0 for x in c)
                shifted += 1
                if shifted <= 3:
                    j = next(j for j, x in enumerate(c) if x < 0)
                    print("negative Newton coefficient (r,m,j,value):",
                          r, m, j, c[j], flush=True)
                t = 0
                while min(c) < 0:
                    if c[0] < 0:
                        print("NEGATIVE FULL COEFFICIENT: r,m,n,d,difference =",
                              r, m, N+t, m+N+t-r, c[0], flush=True)
                        return
                    for j in range(L-1):
                        c[j] += c[j+1]
                    t += 1
                maxshift = max(maxshift, t)
        if r == first or r % 16 == 0 or r == 2 or monotonic()-started > 260:
            print("completed r =", first, "down to", r, "rays,coeffs,neg,zero =",
                  rays, coeffs, negatives, zeros, "min(value,r,m,j) =", minimum,
                  "shifted,maxshift =", shifted, maxshift,
                  "seconds =", round(monotonic()-started, 1), flush=True)
        if monotonic()-started > 260 and r > 2:
            print("resume at r =", r-1, flush=True)
            break
    h, a, r, m = closest
    print("closest H(0)/right: (r,m), floor(10^15 H(0)/right) =",
          (r,m), 10**15*h//a, flush=True)

sweep(128)
```
