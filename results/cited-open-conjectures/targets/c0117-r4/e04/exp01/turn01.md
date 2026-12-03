```python
from math import comb, factorial
from operator import mul
from time import monotonic

start = monotonic()
S, J = 256, 64
fac = [factorial(s) for s in range(S + 1)]

# U[k][s] counts permutations of size s with LIS <= k.
# For F_k(z) = sum_s U[k][s] z^s/(s!)^2, Desnanot-Jacobi on
# Gessel's determinant gives
# F_{k-1} F_{k+1} = F_k (F'_k + z F''_k) - z (F'_k)^2.
# Extract z^n, multiply by (n!)^2, and solve for U[k][n+1].
U = [[fac[s] if s <= k else 0 for s in range(S + 1)]
     for k in range(S + 2)]
for s in range(2, S + 1):
    n = s - 1
    b = [comb(n, i) for i in range(s)]
    square = [v*v for v in b]
    cross = [b[i] * (b[i] - b[i-1]) for i in range(1, s)]
    for k in range(1, s):
        lo, mid, hi = U[k-1], U[k], U[k+1]
        rhs = sum(w*a*c for w, a, c in zip(square, lo, hi[n::-1]))
        known = sum(w*a*c for w, a, c in zip(cross, mid[1:s], mid[n:0:-1]))
        mid[s] = rhs - known

H = [[0] * (J + 1) for _ in range(S + 1)]
H[0][0] = 1
for s in range(1, S + 1):
    assert U[1][s] == 1 and U[2][s] == comb(2*s, s)//(s+1)
    for j in range(min(s-1, J) + 1):
        H[s][j] = U[s-j][s] - U[s-j-1][s]
    assert H[s][0] == 1 and min(H[s]) >= 0
    if s >= 2:
        assert H[s][1] == (s-1)**2

# Independent RSK check by adding a box to standard Young tableaux.
shapes = {(): 1}
for s in range(1, 25):
    nxt = {}
    for p, f in shapes.items():
        for i in range(len(p)):
            if i == 0 or p[i-1] > p[i]:
                q = p[:i] + (p[i]+1,) + p[i+1:]
                nxt[q] = nxt.get(q, 0) + f
        q = p + (1,)
        nxt[q] = nxt.get(q, 0) + f
    shapes = nxt
    row = [0] * (J+1)
    for p, f in shapes.items():
        row[s-p[0]] += f*f
    assert row == H[s] and sum(row) == fac[s]
print("Exact counts ready; all RSK rows through 24 agree.", flush=True)

rays = direct = direct_pos = 0
ties = [0, 0, 0]  # t<2, t=2, t>2
initial_neg = shifted = max_shift = skipped = 0
cert_pos = cert_zero = 0
best = best_base = first_nontrivial_tie = None

for d in range(2, J+1):
    base = 2*d
    left = [r[:min(d+1, max(1, s))] for s, r in enumerate(H)]
    right = [r[d::-1] for r in H]
    for m in range(2, base):
        rays += 1
        lm, lu = left[m-1], left[m]
        values = []
        for n in range(m, 4*d):
            A = sum(map(mul, lm, right[n+1]))
            B = sum(map(mul, lu, right[n]))
            D = A-B
            t = m+n-d
            if D < 0:
                print("CANDIDATE (d,m,n,t,A,B,D)", (d,m,n,t,A,B,D), flush=True)
                raise SystemExit
            if n < base:
                direct += 1
                if D == 0:
                    ties[0 if t < 2 else 1 if t == 2 else 2] += 1
                    if t > 2 and first_nontrivial_tie is None:
                        first_nontrivial_tie = (d,m,n,t,A,B)
                else:
                    direct_pos += 1
                    if best is None or D < best[0]:
                        best = (D,d,m,n,t,A,B)
            else:
                values.append(D)
                if n == base and (best_base is None or D < best_base[0]):
                    best_base = (D,d,m,n,t,A,B)

        col = []
        while values:
            col.append(values[0])
            values = [b-a for a,b in zip(values, values[1:])]
        assert len(col) == 2*d and col[-1] == fac[2*d]//fac[d]
        neg = sum(v < 0 for v in col)
        initial_neg += neg
        if neg:
            shifted += 1
        offset = 0
        while min(col) < 0:
            if col[0] < 0:
                print("CANDIDATE after shift (d,m,n,t,D)",
                      (d,m,base+offset,m+base+offset-d,col[0]), flush=True)
                raise SystemExit
            for i in range(len(col)-1):
                col[i] += col[i+1]
            offset += 1
        skipped += offset
        max_shift = max(max_shift, offset)
        zeros = col.count(0)
        cert_zero += zeros
        cert_pos += len(col) - zeros
    if d % 16 == 0:
        print("through d", d, "rays", rays, "direct", direct,
              "certified entries (+,0)", (cert_pos, cert_zero),
              "elapsed", round(monotonic()-start, 1), flush=True)

print("direct positives; ties split by t<2, t=2, t>2:", direct_pos, ties)
print("first tie above support floor:", first_nontrivial_tie)
print("negative initial entries, rays advanced, total advance, largest advance:",
      initial_neg, shifted, skipped, max_shift)
print("least positive direct and least ray-base D, as (D,d,m,n,t,A,B):",
      best, best_base)
```
