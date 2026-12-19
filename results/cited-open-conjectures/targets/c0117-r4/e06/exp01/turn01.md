```python
from math import comb, factorial
from itertools import permutations
from bisect import bisect_left

# F[k][s] = number of size-s permutations with LIS at most k.
# Compute Gessel's determinants by the adjacent-minor (Toda) identity.
N, Kmax = 420, 6
M = N + Kmax
sq, dsq = [], []
for s in range(M + 1):
    b = [1]
    for i in range(1, s + 1):
        b.append(b[-1] * (s + 1 - i) // i)
    sq.append([v*v for v in b])
    dsq.append([(b[i] - (b[i-1] if i else 0))**2 for i in range(s//2 + 1)])

F = [[1] + [0]*M, [1]*(M+1)]
for k in range(1, Kmax):
    a, b = F[k-1], F[k]
    c = []
    for s in range(len(b)-1):
        num = sum(w*b[i]*b[s+1-i] for i, w in enumerate(dsq[s]))
        rem = sum(sq[s][i]*a[i]*c[s-i] for i in range(1,s+1)) if k > 1 else 0
        c.append(num-rem)
    F.append(c)
h = [[0]*(N+1)] + [[F[k][s]-F[k-1][s] for s in range(N+1)]
                     for k in range(1,Kmax+1)]
assert all(F[2][s] == comb(2*s,s)//(s+1) for s in range(N+1))
for s in range(1,9):
    counts = [0]*(s+1)
    for p in permutations(range(s)):
        tails = []
        for v in p:
            j = bisect_left(tails,v)
            if j == len(tails): tails.append(v)
            else: tails[j] = v
        counts[len(tails)] += 1
    assert all(h[k][s] == (counts[k] if k <= s else 0) for k in range(1,Kmax+1))
print("Gessel rows checked against direct permutations through size 8 and Catalan through", N)

def minor(a,s):
    return a[s]*a[s+2]-a[s+1]**2

starts = [None,1]
for k in range(2,Kmax+1):
    A = lambda s: minor(F[k],s)+minor(F[k-1],s)
    L = k*k*(k-1)**2
    s = next(s for s in range(k,N-2)
             if minor(h[k],s) >= 0 and A(s+1) >= L*A(s)
             and h[k][s+1] >= (k-1)**2*h[k][s])
    starts.append(s)
    print("width, first certificate index:",k,s)

for K in range(4,Kmax+1):
    t, Q, S = K+1, (K-1)**2, max(starts[1:K+1])
    pos = zero = neg = 0
    cut = []
    least = None
    worst_ratio = None
    uncertified = []
    for m in range(2,S+1):
        # At anchor u bound |remainder(u+v)| by R(u)*Q**v.
        def R(u):
            return (F[K-1][u+1]+F[K-1][u] +
                    sum(h[i][m-1]*F[t-i][u+1]+h[i][m]*F[t-i][u]
                        for i in range(2,K+1)))
        def tail(u):
            return (F[K][u+1] >= Q*F[K][u] and
                    F[K][u+1]-F[K][u] >= R(u))
        if tail(N-1):
            lo,hi = m,N-1
            while lo < hi:
                mid = (lo+hi)//2
                if tail(mid): hi = mid
                else: lo = mid+1
            u = lo
            cut.append((u,m))
        else:
            uncertified.append(m)
            u = N
        for n in range(m,u):
            a = sum(h[i][m-1]*h[t-i][n+1] for i in range(1,K+1))
            b = sum(h[i][m]*h[t-i][n] for i in range(1,K+1))
            d = a-b
            pos += d>0
            zero += d==0
            neg += d<0
            if d<0:
                print("COUNTEREXAMPLE m,n,t,A,B,D:",m,n,t,a,b,d)
                raise SystemExit
            if d>0 and (least is None or d < least[0]):
                least = (d,m,n,a,b)
            if b and d>0 and (worst_ratio is None or d*worst_ratio[1] < worst_ratio[0]*b):
                worst_ratio = (d,b,m,n)
    print("degree,S:",t,S,"finite (+,0,-):",(pos,zero,neg),
          "max (cutoff,m):",max(cut,default=None),"uncertified short m:",uncertified)
    print("least positive (D,m,n,A,B):",least)
    if worst_ratio:
        print("least positive D/B at (m,n):",worst_ratio[2:])
    if t==5:
        print("degree-5 first tail cutoff for each m=2..S:",[u for u,m in cut])
```
