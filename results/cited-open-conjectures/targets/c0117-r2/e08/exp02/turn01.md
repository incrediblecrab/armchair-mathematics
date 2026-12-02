```python
from math import comb, factorial, isqrt
from fractions import Fraction
from itertools import product

N = 205
S = 2*N - 1
fac = [factorial(s) for s in range(S+1)]
sq, rhs = [], []
for s in range(S+1):
    b = [comb(s, j) for j in range(s+1)]
    sq.append([v*v for v in b])
    rhs.append([(b[j] - (b[j-1] if j else 0))**2 for j in range(s//2+1)])

# C[s,k] = (s!)^2 [z^s] F_k. In the Toda RHS, pair terms
# indexed by j and s+1-j; their combined multiplier is rhs[s][j].
p = [[0]*(N+1) for _ in range(N+1)]
p[0][0] = 1
prev = [1] + [0]*S
cur = [1]*(S+1)
for s in range(1, N+1):
    p[s][1] = 1
for k in range(2, N+1):
    limit = S+1-k
    nxt = fac[:k+1]
    for s in range(k+1, limit+1):
        a = sum(w*cur[j]*cur[s+1-j] for j,w in enumerate(rhs[s]))
        b = sum(w*nxt[j]*prev[s-j] for j,w in enumerate(sq[s][:-1]))
        nxt.append(a-b)
    for s in range(k, N+1):
        p[s][k] = nxt[s]-cur[s]
    prev, cur = cur, nxt

for s in range(2, N+1):
    assert all(v > 0 for v in p[s][1:s+1]) and sum(p[s]) == fac[s]
    assert p[s][2] == comb(2*s,s)//(s+1)-1
    assert p[s][s] == 1 and p[s][s-1] == (s-1)**2

L = [[0]*(N+1) for _ in range(N)]
for s in range(1,N):
    for k in range(1,s+1):
        L[s][k] = p[s-1][k]*p[s+1][k] - p[s][k]**2

def coefficients(m,n,d):
    B = M = 0
    for i in range(max(1,d-n), min(m,d-1)+1):
        j = d-i
        w = p[m][i]*p[n][j]
        B += w
        if L[m][i] < 0 < L[n][j]:
            M += w
    A = sum(p[m-1][i]*p[n+1][d-i]
            for i in range(max(1,d-n-1), min(m-1,d-1)+1))
    return A,B,M

assert coefficients(3,5,4) == (512,226,164)
rows = []
for T in (288,320,352):
    for g in range(T % 2, isqrt(9*T)+1, 2):
        if g*g < T:
            continue
        m,n = (T-g)//2,(T+g)//2
        for d in range(T//2-isqrt(T), T//2+isqrt(T)+1):
            A,B,M = coefficients(m,n,d)
            assert B > 0 and 0 <= M <= B
            rows.append((T,m,n,d,A,B,M))

def ratio(r):
    return Fraction(r[4],r[5])

def share(r):
    return Fraction(r[6],r[5])

scale = 10**9
for T,major in product((288,320,352), (False,True)):
    group = [r for r in rows if r[0]==T and (2*r[6]>=r[5])==major]
    print("T,major,count:", T,major,len(group))
    if group:
        lo = min(group,key=ratio)
        hi = max(group,key=share)
        print("  min A/B: (m,n,d), floor(1e9*A/B), floor(1e9*M/B):",
              lo[1:4], scale*ratio(lo)//1, scale*share(lo)//1)
        print("  max M/B: (m,n,d), floor(1e9*M/B):", hi[1:4], scale*share(hi)//1)

print("A<B, A=B, A>B:", *(sum((a>b)-(a<b)==sign for _,_,_,_,a,b,_ in rows)
                              for sign in (-1,0,1)))
for major in (False,True):
    group = [r for r in rows if (2*r[6]>=r[5])==major]
    if group:
        lo = min(group,key=ratio)
        print("exact minimum, major =",major,": (m,n,d), A, B, M =",lo[1:])
```
