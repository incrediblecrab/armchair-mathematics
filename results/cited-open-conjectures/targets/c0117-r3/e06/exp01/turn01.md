```python
from math import comb, factorial
from itertools import permutations
from bisect import bisect_left
from fractions import Fraction

N = 201
M = N + 1  # One extra row only for diagnosing a failure at the scan boundary.
top = 2*M - 1
fac = [factorial(n) for n in range(top+1)]
sq, diff = [], []
for n in range(top+1):
    b = [comb(n,i) for i in range(n+1)]
    sq.append([x*x for x in b])
    diff.append([(b[i] - (b[i-1] if i else 0))**2 for i in range(n//2+1)])

# F_k(n) counts LIS <= k. For G_k(t)=sum F_k(n)t^n/(n!)^2,
# the two-time Toda minor identity for Gessel's determinant gives
# G_{k-1}G_{k+1}=G_k(G_k'+tG_k'')-t(G_k')^2.
# Pairing terms i,n+1-i on the right gives the weights in diff[n].
prev = [1] + [0]*top
cur = [1]*(top+1)
A = [[0]*(M+2) for _ in range(M+1)]
A[0][0] = 1
for n in range(1,M+1):
    A[n][1] = 1
for k in range(1,M):
    hi = top-k
    nxt = fac[:k+2] + [0]*(hi-k-1)
    for n in range(k+2,hi+1):
        a = sum(c*cur[i]*cur[n+1-i] for i,c in enumerate(diff[n]))
        b = sum(sq[n][i]*prev[i]*nxt[n-i] for i in range(1,n+1))
        nxt[n] = a-b
    for n in range(k+1,M+1):
        A[n][k+1] = nxt[n]-cur[n]
    prev,cur = cur,nxt

for s in range(1,M+1):
    assert sum(A[s]) == fac[s] and min(A[s][1:s+1]) > 0
for s in range(1,9):
    direct = [0]*(M+2)
    for p in permutations(range(s)):
        tails = []
        for x in p:
            h = bisect_left(tails,x)
            if h == len(tails):
                tails.append(x)
            else:
                tails[h] = x
        direct[len(tails)] += 1
    assert direct == A[s]
print("A(17,9) =", A[17][9])

B = [[0]*(M+2) for _ in range(M)]
for s in range(1,M):
    for k in range(1,s+1):
        B[s][k] = A[s+1][k]-A[s][k-1]
    assert B[s][s] == (2*s-1)*A[s][s]

def diagnostics(v,w,i,j):
    d = i+j
    def term(a,b):
        return A[v][a]*B[w][b]-B[v][a]*A[w][b]
    paired = term(i,j) + (term(j,i) if i != j else 0)
    full = sum(A[v][a]*A[w+1][d-a]-A[v+1][a]*A[w][d-a]
               for a in range(v+2) if 0 <= d-a <= w+1)
    return dict(m=v+1,n=w,d=d,original_pair=paired,full_D=full)

def scan(kind):
    neg = zero = pos = 0
    first = None
    zero_off_col1 = []
    min_gap = None
    for s in range(1, N if kind != "size rate" else N-1):
        end = s if kind == "size rate" else s-1
        for k in range(1,end+1):
            if kind == "TP2":
                lhs = A[s][k]*A[s+1][k+1]
                rhs = A[s][k+1]*A[s+1][k]
                den = A[s][k]*A[s][k+1]
            elif kind == "column rate":
                lhs = B[s][k+1]*A[s][k]
                rhs = B[s][k]*A[s][k+1]
                den = A[s][k]*A[s][k+1]
            else:
                lhs = B[s+1][k]*A[s][k]
                rhs = B[s][k]*A[s+1][k]
                den = A[s][k]*A[s+1][k]
            z = lhs-rhs
            if z < 0:
                neg += 1
                if first is None:
                    j = k if kind == "size rate" else k+1
                    first = (s,k,lhs,rhs,z,diagnostics(s,s+1,k,j))
            elif z == 0:
                zero += 1
                if k != 1 and len(zero_off_col1) < 5:
                    zero_off_col1.append((s,k))
            else:
                pos += 1
                if min_gap is None or z*min_gap[1] < min_gap[0]*den:
                    min_gap = (z,den,s,k)
    print(kind, dict(positive=pos,zero=zero,negative=neg,
                     first_failure=first,first_zeros_off_col1=zero_off_col1))
    if min_gap:
        z,den,s,k = min_gap
        print("  smallest strict adjacent ratio difference at", (s,k),
              "=", Fraction(z,den))

for kind in ("TP2","column rate","size rate"):
    scan(kind)
print("Additional TP2 support-edge minors (k=s):",
      sum(A[s][s]*A[s+1][s+1]-A[s][s+1]*A[s+1][s] == 1
          for s in range(1,N)), "equal to 1.")
```
