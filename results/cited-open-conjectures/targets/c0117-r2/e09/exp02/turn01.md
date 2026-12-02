```python
from collections import Counter, deque
from itertools import permutations
from bisect import bisect_left
from math import comb, factorial
from time import monotonic
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

start = monotonic()
R, x, b = ring("x,b", ZZ)
S = 2050
U = [[1] + [0]*S, [1]*(S+1)]
p = [[0]*(S+1), [0] + [1]*S]

# With A=I_0(2t), b=I_1(2t)/A, x=1/t, differentiate A^k*g / factor A^k.
def deriv(g, k):
    return -x*x*g.diff(x) + (2-x*b-2*b*b)*g.diff(b) + 2*k*b*g

# Convert A^k*g into (s!)^2 [t^(2s)] of Gessel's determinant.
def column(g, k):
    L = max(a for a,j in g)
    groups = [[] for _ in range(L+1)]
    for (a,j), c in g.items():
        assert 0 <= j <= k and a % 2 == j % 2
        groups[a].append((j, int(c)))
    hist = deque(maxlen=L+1)
    prev = [1]+[0]*k
    out = []
    for l in range(2*S+L+1):
        if l:
            cur = [0]*(k+1)
            for j in range(l%2, k+1, 2):
                v = (j*prev[j-1] if j else 0) + ((k-j)*prev[j+1] if j<k else 0)
                cur[j], rem = divmod(2*((l+1)//2)*v, l+j)
                assert rem == 0
            prev = cur
        hist.append(prev)
        if l >= L and (l-L)%2 == 0:
            s = (l-L)//2
            acc, den = 0, 1
            for a, (row, group) in enumerate(zip(hist, groups)):
                if a:
                    factor = s+(a+1)//2
                    acc *= factor
                    den *= factor
                acc += sum(c*row[j] for j,c in group)
            u, rem = divmod(acc, den)
            assert rem == 0
            out.append(u)
    return out

brute = [[0]*9 for _ in range(9)]
for s in range(1,9):
    for pi in permutations(range(s)):
        tails = []
        for v in pi:
            j = bisect_left(tails,v)
            if j == len(tails): tails.append(v)
            else: tails[j] = v
        brute[s][len(tails)] += 1

def moment(k,N):
    u,v = U[k],U[k-1]
    H = u[N-1]*u[N+1]-u[N]**2
    J = u[N]*u[N+2]-u[N+1]**2
    C = u[N-1]*v[N+1]+u[N+1]*v[N-1]-2*u[N]*v[N]
    T = k*k*(k-1)**2*H
    en = p[k][N+1]-p[k-1][N]
    B = (k-1)**2*p[k][N]
    return (H>0,H>=C,J>=T,en>=B), ((10**9*(J-T))//T,(10**9*(en-B))//B)

def prefix(K,N):
    counts = [Counter() for _ in range(3)]
    first = [None]*3
    def add(i,a,b,s,k):
        sign = (a>b)-(a<b)
        counts[i][sign] += 1
        if sign<0 and first[i] is None: first[i] = (s,k)
    def h(s,k):
        j = min(s,k)
        return p[j][s+1]-p[j-1][s],p[j][s]
    for s in range(1,N+1):
        for k in range(2,min(K,s)+1):
            a,b0 = h(s,k)
            c,d = h(s,k-1)
            add(1,a*d,c*b0,s,k)
        if s == N: break
        for k in range(1,min(K,s+1)+1):
            a,b0 = h(s+1,k)
            c,d = h(s,k)
            add(0,a*d,c*b0,s,k)
            if k>=2:
                add(2,p[k][s+1]*p[k-1][s],p[k][s]*p[k-1][s+1],s,k)
    print("prefix K,N",K,N,"(negative,equal,positive) size,width,odds",
          [tuple(c[i] for i in (-1,0,1)) for c in counts],"first negative",first,flush=True)

gprev,g = R.one,R.one
for k in range(2,17):
    dg = deriv(g,k-1)
    gn = (g*(deriv(dg,k-1)+x*dg)-dg*dg).exquo(4*gprev)
    gprev,g = g,gn
    u = column(g,k)
    assert len(u)==S+1 and u[:k+1]==[factorial(s) for s in range(k+1)]
    if k==2: assert all(v==comb(2*s,s)//(s+1) for s,v in enumerate(u))
    pk = [v-w for v,w in zip(u,U[-1])]
    assert all(v>0 for v in pk[k:]) and not any(pk[:k])
    if k<=8: assert all(pk[s]==brute[s][k] for s in range(1,9))
    U.append(u); p.append(pk)
    results = [moment(k,N) for N in (512,1024,2048)]
    print("k",k,"flags H>0,H>=C,J>=T,h>=bound at N=512,1024,2048",
          ["".join(str(int(v)) for v in flags) for flags,_ in results],
          "last two relative margins floored *1e9",[v for _,v in results],
          "seconds",round(monotonic()-start,1),flush=True)
    if k in (12,13,14,15,16):
        for N in (512,1024,2048):
            if all(all(moment(j,N)[0]) for j in range(2,k+1)):
                prefix(k,N)
                break
        else: print("needs N=4096",k,flush=True)
```
