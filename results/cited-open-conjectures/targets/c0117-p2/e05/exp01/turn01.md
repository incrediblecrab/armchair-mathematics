```python
from math import comb, factorial
from operator import mul
from time import monotonic

start = monotonic()
N, K = 257, 64
T = N + K - 1
C = [[comb(n, i) for i in range(n + 1)] for n in range(T + 1)]
B = [[c*c for c in row] for row in C]
W = [[(row[i] - (row[i-1] if i else 0))**2
      for i in range(n//2 + 1)] for n, row in enumerate(C)]

# F_k(x) = sum_s u_k(s) x^s/(s!)^2, x=t*z.
# Differentiating Gessel's Toeplitz minor in t and z shifts its last
# row and column. Desnanot-Jacobi gives
# F_{k-1} F_{k+1} = F_k (F_k' + x F_k'') - x (F_k')^2.
# W combines the two symmetric terms on the right after scaling by (s!)^2.
U = [[1] + [0]*T, [1]*(T+1)]
for k in range(1, K):
    prev, cur = U[-2:]
    nxt = []
    for s in range(len(cur)-1):
        rhs = sum(w*cur[i]*cur[s+1-i] for i, w in enumerate(W[s]))
        lhs_known = sum(B[s][i]*prev[i]*nxt[s-i] for i in range(1, s+1))
        nxt.append(rhs - lhs_known)
    U.append(nxt)

A = [[0] + [U[k][s]-U[k-1][s] for k in range(1, K+1)]
     for s in range(N+1)]
assert all(U[2][s] == comb(2*s, s)//(s+1) for s in range(N+1))
assert all(sum(A[s]) == factorial(s) for s in range(1, K+1))
assert A[7][1:8] == [1, 428, 2332, 1821, 421, 36, 1]
assert all((A[s][k] > 0) if 1 <= k <= s else (A[s][k] == 0)
           for s in range(N+1) for k in range(1, K+1))

def runs(nums):
    out = []
    for v in nums:
        if out and v == out[-1][1]+1:
            out[-1][1] = v
        else:
            out.append([v, v])
    return ",".join(str(a) if a == b else f"{a}-{b}" for a,b in out) or "none"

bad = [set() for _ in range(K+1)]
viol = []
for k in range(1, K+1):
    for s in range(1, N):
        p, q, r = A[s-1][k], A[s][k], A[s+1][k]
        if p*r < q*q:
            bad[k].add(s)
            if s >= 3*k:
                viol.append((k,s))
print("All negative curvature centers (k: inclusive s-runs):")
for k in range(1, K+1, 4):
    print("  ".join(f"{j}: {runs(sorted(bad[j]))}" for j in range(k,k+4)))
print("Negative total:", sum(map(len,bad)), "at s>=3k:", len(viol),
      "centers tested at s>=3k:", sum(N-3*k for k in range(1,K+1)))
if viol:
    k,s = viol[0]
    print("First threshold failure (k,s,previous,center,next):",
          k,s,A[s-1][k],A[s][k],A[s+1][k])
print("Count table and curvatures finished in", round(monotonic()-start,2), flush=True)

# For fixed d,m the pairing criterion needs positivity at m-1 for
# every width <d and no negative curvature center in [m,n].
rev = [row[::-1] for row in A]
cert = direct = zero = neg = 0
min_abs = min_rel = first_neg = first_zero = None
bad_union = set(bad[1])
for d in range(3, K+2):
    bad_union.update(bad[d-1])
    next_bad = N
    for m in range(N-1, 1, -1):
        if m in bad_union:
            next_bad = m
        lo = max(m, d+33-m)
        if lo >= N:
            continue
        direct_lo = lo if m < d else max(lo, next_bad)
        cert += direct_lo-lo
        left = A[m-1][1:d]
        right = A[m][1:d]
        for n in range(direct_lo, N):
            # All i=1,...,d-1, including zero counts on either side.
            L = sum(map(mul, left, rev[n+1][K+1-d:K]))
            R = sum(map(mul, right, rev[n][K+1-d:K]))
            assert R > 0
            D = L-R
            direct += 1
            if D < 0:
                neg += 1
                if first_neg is None:
                    first_neg = (m,n,d,L,R)
            elif D == 0:
                zero += 1
                if first_zero is None:
                    first_zero = (m,n,d,L,R)
            else:
                if min_abs is None or D < min_abs[0]:
                    min_abs = (D,R,m,n,d)
                if min_rel is None or D*min_rel[1] < min_rel[0]*R:
                    min_rel = (D,R,m,n,d)
assert cert+direct == sum(max(0, min(K+1,m+n-33)-2)
                          for m in range(2,N) for n in range(m,N))
print("total, pairing-certified, direct, direct-positive, direct-zero, direct-negative:",
      cert+direct,cert,direct,direct-zero-neg,zero,neg)
for label, result in (("minimum positive D",min_abs),("minimum positive D/R",min_rel)):
    if result:
        D,R,m,n,d = result
        print(label, "(m,n,d) =", (m,n,d), "L =", D+R, "R =", R,
              "D =", D, "floor(10^12 D/R) =", 10**12*D//R)
if first_neg:
    print("CONJECTURE COUNTEREXAMPLE (m,n,d,L,R):",first_neg)
if first_zero:
    print("First direct equality:",first_zero)
print("Elapsed seconds:", round(monotonic()-start,2))
```
