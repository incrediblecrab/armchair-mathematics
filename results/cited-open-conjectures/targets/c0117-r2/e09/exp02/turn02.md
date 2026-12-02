```python
from collections import Counter, deque
from math import factorial
from time import monotonic
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

start = monotonic()
K, S = 16, 4098
R, x, b = ring("x,b", ZZ)

# Independently construct Gessel's determinants by Desnanot-Jacobi on
# contiguous Toeplitz minors, with x=1/t and b=I_1(2t)/I_0(2t).
cur = [R.one, b]
for j in range(1, K-1):
    cur.append(cur[-2] - j*x*cur[-1])
prev = [R.one]*K
U = [[1]+[0]*S, [1]*(S+1)]
p = [[0]*(S+1), [0]+[1]*S]

def column(g,k):
    L = max(a for a,j in g)
    groups = [[] for _ in range(L+1)]
    for (a,j),v in g.items():
        assert 0 <= j <= k and (a-j)%2 == 0
        groups[a].append((j,int(v)))
    hist = deque(maxlen=L+1)
    row = [1]+[0]*k
    out = []
    for l in range(2*S+L+1):
        if l:
            new = [0]*(k+1)
            for j in range(l%2,k+1,2):
                v = (j*row[j-1] if j else 0)+((k-j)*row[j+1] if j<k else 0)
                new[j],r = divmod(2*((l+1)//2)*v,l+j)
                assert r == 0
            row = new
        hist.append(row)
        if l>=L and (l-L)%2==0:
            s = (l-L)//2
            acc,den = 0,1
            for a,(r,group) in enumerate(zip(hist,groups)):
                if a:
                    factor = s+(a+1)//2
                    acc *= factor
                    den *= factor
                acc += sum(v*r[j] for j,v in group)
            u,rem = divmod(acc,den)
            assert rem == 0
            out.append(u)
    return out

def measures(k,s):
    u,v = U[k],U[k-1]
    H = u[s-1]*u[s+1]-u[s]**2
    J = u[s]*u[s+2]-u[s+1]**2
    C = u[s-1]*v[s+1]+u[s+1]*v[s-1]-2*u[s]*v[s]
    T = k*k*(k-1)**2*H
    e = p[k][s+1]-p[k-1][s]
    B = (k-1)**2*p[k][s]
    return (H,H-C,J-T,e-B),(H,T,B)

def prefix(K,N):
    cs = [Counter() for _ in range(3)]
    def check(i,a,b):
        cs[i][(a>b)-(a<b)] += 1
    def h(s,k):
        j=min(s,k)
        return p[j][s+1]-p[j-1][s],p[j][s]
    for s in range(1,N+1):
        for k in range(2,min(s,K)+1):
            a,b0=h(s,k)
            c,d=h(s,k-1)
            check(1,a*d,c*b0)
        if s<N:
            for k in range(1,min(s+1,K)+1):
                a,b0=h(s+1,k)
                c,d=h(s,k)
                check(0,a*d,c*b0)
                if k>=2:
                    check(2,p[k][s+1]*p[k-1][s],p[k][s]*p[k-1][s+1])
    return [tuple(c[i] for i in (-1,0,1)) for c in cs]

bases = {}
for k in range(2,K+1):
    nxt = [(cur[a]**2-cur[abs(a-1)]*cur[a+1]).exquo(prev[a])
           for a in range(K-k+1)]
    prev,cur = cur,nxt
    u=column(cur[0],k)
    assert len(u)==S+1 and u[:k+1]==[factorial(s) for s in range(k+1)]
    p.append([a-b0 for a,b0 in zip(u,U[-1])])
    U.append(u)
    for s in range(k,4097):
        z,_ = measures(k,s)
        if z[0]>0 and min(z[1:])>=0:
            bases[k]=s
            break
    grid=[]
    for s in (512,1024,2048,4096):
        z,_=measures(k,s)
        grid.append("".join(str(int(v)) for v in [z[0]>0]+[t>=0 for t in z[1:]]))
    print("width",k,"first simultaneous base",bases.get(k),"grid",grid,
          "seconds",round(monotonic()-start,1),flush=True)
    if k in (12,16) and all(j in bases for j in range(2,k+1)):
        N=max(bases[j] for j in range(2,k+1))
        margins=[]
        for j in range(2,k+1):
            z,den=measures(j,N)
            assert z[0]>0 and min(z[1:])>=0
            margins.append(tuple(10**9*a//b0 for a,b0 in zip(z[1:],den)))
        print("common base",k,N,"minimum floored relative margins * 1e9 for",
              "(H-C)/H,(J-T)/T,(e-B)/B",tuple(map(min,zip(*margins))),
              "prefix size,width,odds (-,=,+)",prefix(k,N),flush=True)
```
