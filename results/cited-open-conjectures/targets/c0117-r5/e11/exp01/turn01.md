```python
from math import comb, factorial, isqrt, prod
from itertools import permutations
from collections import Counter, defaultdict
from bisect import bisect_left

def dim(lam):
    return factorial(sum(lam)) // prod(
        w-c+sum(v > c for v in lam[i+1:])
        for i,w in enumerate(lam) for c in range(w))

checked = 0
for n in range(1,9):
    count, increases = Counter(), Counter()
    for p in permutations(range(1,n+1)):
        rows = []
        for x in p:
            for row in rows:
                t = bisect_left(row,x)
                if t == len(row):
                    row.append(x)
                    break
                x,row[t] = row[t],x
            else:
                rows.append([x])
        lam = tuple(map(len,rows))
        count[lam] += 1
        increases[lam] += n+1-rows[0][-1]
    for lam,a in count.items():
        k = lam[0]
        f, g = dim(lam), dim((k+1,)+lam[1:])
        hooks = [k-i-1+sum(v>i for v in lam) for i in range(k)]
        assert a == f*f and increases[lam] == f*g
        assert g*prod(h+1 for h in hooks) == f*(n+1)*prod(hooks)
        assert k*g >= n*f and (n+k*k)*g <= n*(n+1)*f
        checked += 1
print("exact permutation/shape and hook checks:",checked,"shapes;",sum(factorial(i) for i in range(1,9)),"permutations")

def lis_rows(M):
    # Gessel's Toeplitz determinants in t=z^2. The Toda identity is
    # F_{k+1} F_{k-1} = F_k (t F_k')' - t (F_k')^2.
    N = 2*M
    B = [[comb(s,i) for i in range(s+1)]+[0] for s in range(N+1)]
    fac = [factorial(s) for s in range(N+1)]
    A = [[0]*(s+1) for s in range(M+1)]
    prev,cur = [1]+[0]*N,[1]*(N+1)
    for s in range(1,M+1):
        A[s][1]=1
    for k in range(1,M):
        nxt = fac[:k+2]
        for s in range(k+2,len(cur)-1):
            b = B[s]
            v = sum(b[i]*(b[i]-b[i+1])*cur[i+1]*cur[s-i] for i in range(s+1))
            v -= sum(b[i]**2*nxt[i]*prev[s-i] for i in range(s))
            assert cur[s] <= v <= fac[s]
            nxt.append(v)
        for s in range(k+1,M+1):
            A[s][k+1]=nxt[s]-cur[s]
        prev,cur=cur,nxt
    assert all(sum(A[s])==fac[s] for s in range(1,M+1))
    return A

M=96
A=lis_rows(M)
assert A[17][9]==4142847526101
def end(S,T,C,k):
    if S<=T:
        return (k*(C-S)-1)//((k-1)*S+T)
    r=k*k
    b=T+r*S-C
    disc=b*b+4*T*(r*(C-S)-1)
    if disc<0:
        return -1
    return (isqrt(disc)-b)//(2*T)

res={}
for m in range(24,M+1):
    deg=defaultdict(list)
    for j in range(2,m):
        S,T,C=A[m-1][j],A[m-1][j-1],A[m][j]
        assert C-T <= (2*m-3)*S
        for k in range(1,2*m-3):
            d=j+k
            lo=max(193,4*m,d+49-m)
            hi=end(S,T,C,k)
            if hi>=lo:
                assert S>T and k*k<4*m
                r=k*k
                q=lambda n:(n+1)*(r*S+n*T)-C*(n+r)
                assert q(lo)<0 and q(hi)<0<=q(hi+1)
                if 13<=d<=3*m-5:
                    deg[d].append((hi,j,k,lo))
    res[m]={d:max(v) for d,v in deg.items()}
first=next((m for m,v in res.items() if v),None)
print("range n>=max(193,4m), d>=13, h>=49; first surviving m:",first)
for m in sorted(set(range(24,33))|{40,48,56,64,72,80,88,96}|({first} if first else set())):
    row=res[m]
    print("m",m,"surviving degrees",(min(row),max(row),len(row)) if row else None,
          "interval endpoint winner (hi,j,k,lo,d)",max(((*v,d) for d,v in row.items()),default=None),
          "distinct (n,d)",sum(v[0]-v[3]+1 for v in row.values()))
if first is not None:
    print("first residual row: d -> (hi,j,k,lo)",sorted(res[first].items()))
```
