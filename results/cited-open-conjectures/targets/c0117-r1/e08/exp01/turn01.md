```python
from math import comb, factorial
from collections import Counter

K, N = 20, 385
T = N + K
A = [[1] + [0]*T, [1]*(T+1)]

# Gessel's Toeplitz determinants F_k(t)=sum_s A[k][s] t^s/(s!)^2.
# The contiguous-minor identity is
# F_{k+1} F_{k-1} = F_k (t F_k'' + F_k') - t (F_k')^2.
weights = []
for n in range(T):
    c = [comb(n, j) for j in range(n+1)]
    weights.append(([v*v for v in c],
                    [c[j]*(c[j] - (c[j-1] if j else 0)) for j in range(n+1)]))
for k in range(1, K):
    a, b = A[k], A[k-1]
    out = []
    for n in range(len(a)-1):
        sq, w = weights[n]
        v = sum(w[j]*a[j]*a[n+1-j] for j in range(n+1))
        v -= sum(sq[j]*b[j]*out[n-j] for j in range(1, n+1))
        out.append(v)
    A.append(out)

assert all(A[2][s] == comb(2*s, s)//(s+1) for s in range(N+1))
assert all(A[k][s] == factorial(s) for k in range(1,K+1) for s in range(k+1))
P = [[A[k][s]-A[k-1][s] if k else int(s == 0) for k in range(K+1)]
     for s in range(N+1)]
assert P[6][1:7] == [1,131,381,181,25,1]
assert all(min(row) >= 0 for row in P)

def H(a,s):
    return a[s-1]*a[s+1]-a[s]**2

def D(m,n,d):
    return sum(P[m-1][i]*P[n+1][d-i]-P[m][i]*P[n][d-i] for i in range(1,d))

starts = set()
onsets = {}
print("k | first strictly LC center after last nonpositive (through s=384) | first permanent moment certificate")
for k in range(2,K+1):
    a,b = A[k],A[k-1]
    p = [row[k] for row in P]
    stop = max(s for s in range(k,N) if H(p,s) <= 0)
    onset = stop+1 if stop+1 < N else None
    onsets[k] = onset
    L = (k*(k-1))**2
    h = next((s for s in range(k,N-1)
              if H(a,s) > a[s-1]*b[s+1]+a[s+1]*b[s-1]-2*a[s]*b[s]
              and H(a,s+1) > L*H(a,s)), None)
    print(k, onset, h)
    for center in (onset,h):
        if center is not None:
            for m in range(max(2,center-2),min(N,center+3)):
                for d in {k+1,2*k}:
                    if d-1 <= K:
                        starts.add((m,d))

counts = Counter()
least = bad = None
for m,d in sorted(starts):
    for n in range(m,N):
        v = D(m,n,d)
        counts[("positive" if v>0 else "negative" if v<0 else "zero",
                "n>=257" if n>=257 else "n<257")] += 1
        if v>0 and (least is None or v<least[0]):
            least = (v,m,n,d)
        if v<0 and bad is None:
            bad = (m,n,d,v)
print("distinct (m,d) starts:",len(starts),"exact D signs:",dict(counts))
print("least positive (D,m,n,d):",least,"first counterexample (m,n,d,D):",bad)
for k in (5,8):
    s = onsets[k]-1
    print("last width failure and full diagonal coefficient:",
          "k,s,d =", (k,s,2*k), "width Hankel =",H([row[k] for row in P],s),
          "D =",D(s,s,2*k))
```
