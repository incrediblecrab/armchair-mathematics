```python
from math import factorial, gcd, prod
from functools import reduce
from itertools import product
from time import monotonic
from ctypes.util import find_library
from shutil import which

print("native arithmetic:", find_library("gmp"), "compiler:", which("cc"), flush=True)

def moments(x, N, V):
    out = [[1]+[0]*V]
    for n in range(1, N+1):
        p = [x]+[0]*V
        for h in range(1, n):
            a, b = x+h, n-h
            for k in range(min(h,V), 0, -1):
                p[k] = a*p[k]+b*p[k-1]
            p[0] *= a
        out.append(p)
    return out

def detjet(P, J, V):
    r = len(J)
    A = [[P[i+j] for j in J] for i in range(r)]
    scale = 1
    for j in range(r):
        g = reduce(gcd, (z for row in A for z in row[j]))
        scale *= g
        if g > 1:
            for row in A:
                row[j] = [z//g for z in row[j]]
    old = [1]+[0]*V
    for k in range(r-1):
        top = A[k]
        piv = top[k]
        for i in range(k+1,r):
            row = A[i]
            a = row[k]
            for j in range(k+1,r):
                y,z = row[j],top[j]
                q = []
                for h in range(V+1):
                    n = piv[0]*y[h]-a[0]*z[h]
                    for l in range(1,h+1):
                        n += piv[l]*y[h-l]-a[l]*z[h-l]-old[l]*q[h-l]
                    c,rem = divmod(n,old[0])
                    assert not rem
                    q.append(c)
                row[j] = q
        old = piv
    return [scale*c for c in A[-1][-1]]

def quotient(values):
    f = values[:-1]
    newton = []
    fac = 1
    for i in range(len(f)):
        a, rem = divmod(f[0],fac)
        assert not rem
        newton.append(a)
        f = [y-x for x,y in zip(f,f[1:])]
        fac *= i+1
    p = [newton[-1]]
    for i in reversed(range(len(newton)-1)):
        h = i+1
        p = [newton[i]-h*p[0]]+[a-h*b for a,b in zip(p,p[1:])]+[p[-1]]
    val = 0
    for c in reversed(p):
        val = val*len(values)+c
    assert val == values[-1]
    return p

def run(r,s,g):
    start = monotonic()
    V = min(r//2,8)
    J = [s+k+g*(k>=r//2) for k in range(r)]
    S = sum(J)
    D = S+r*(r-1)//2
    L = {v:sum(J[-v:]) for v in range(3,V+1)}
    samples = {v:[] for v in L}
    vand = prod(b-a for k,b in enumerate(J) for a in J[:k])
    for x in range(1,L[V]+3):
        W = max(v for v in L if x<=L[v]+2)
        P = moments(x,J[-1]+r-1,W)
        H = detjet(P,J,W)
        assert H[0] == vand*prod(P[j][0] for j in J)
        for v in L:
            if x<=L[v]+2:
                val,rem = divmod(H[v],prod(P[j][0] for j in J[:-v]))
                assert not rem
                samples[v].append(val)
    rows = []
    for v in L:
        q = quotient(samples[v])
        p = q[:]
        for j in J[:-v]:
            for h in range(j):
                p = [h*p[0]]+[a+h*b for a,b in zip(p,p[1:])]+[p[-1]]
        assert len(p)==S+1
        for t,c in enumerate(p):
            if c<0:
                print("COUNTEREXAMPLE",list(range(r)),J,(t,D-t-v,v),c,flush=True)
                raise SystemExit
        supp = [t for t,c in enumerate(p) if c]
        rows.append((v,len(supp),p.count(0),min(supp),max(supp),
                     len(supp)==max(supp)-min(supp)+1,sum(c<0 for c in q)))
    print("r,s,g", (r,s,g), "v,pos,zero,first,last,no holes,quotient neg:", rows,
          "seconds",round(monotonic()-start,2),flush=True)

for s,g in product((0,1),(0,12,24)):
    run(12,s,g)
run(16,0,0)
for g in (0,48):
    r,s,V = 24,1,8
    J = [s+k+g*(k>=r//2) for k in range(r)]
    x = sum(J[-V:])//2
    start = monotonic()
    P = moments(x,J[-1]+r-1,V)
    H = detjet(P,J,V)
    assert H[0] == prod(P[j][0] for j in J)*prod(b-a for k,b in enumerate(J) for a in J[:k])
    print("rank 24 single-node timing",g,x,round(monotonic()-start,3),flush=True)
```
