```python
from math import comb
from fractions import Fraction as F
import sympy as sp

x = sp.Symbol("x")

def interval(lam, mu):
    n = len(lam)
    lo = mu + (0,) * (n - len(mu))
    states = []
    def visit(s):
        i = len(s)
        if i == n:
            states.append(s)
            return
        hi = min(lam[i], max(s[-1] - 1, 0)) if i else lam[0]
        for v in range(lo[i], hi + 1):
            visit(s + (v,))
    visit(())
    idx = {s:i for i,s in enumerate(states)}
    cells = [(i,v) for i in range(n) for v in range(lo[i]+1, lam[i]+1)]
    edges = {c:[] for c in cells}
    for u,s in enumerate(states):
        for i,v in enumerate(s):
            if v < lam[i] and (i == 0 or s[i-1] > v+1):
                t = s[:i] + (v+1,) + s[i+1:]
                edges[i,v+1].append((u,idx[t]))
    return states, [edges[c] for c in cells], idx[lo], idx[lam]

def sweep(src, edges, reverse=False):
    dst = src.copy()
    if reverse:
        for group in reversed(edges):
            for u,v in group:
                dst[u] += dst[v]
    else:
        for group in edges:
            for u,v in group:
                dst[v] += dst[u]
    return dst

def direct_linear(lam,mu):
    states, edges, bot, top = interval(lam,mu)
    f = [0]*len(states)
    f[bot] = 1
    L = F(0)
    for k in range(1,len(edges)+1):
        f = [v-u for u,v in zip(f,sweep(f,edges))]
        if k == 2:
            assert f[top] == len(states)-2
        L += F((-1)**(k-1)*f[top],k)
    return L

def kernel(lam,mu):
    states, edges, bot, top = interval(lam,mu)
    m, n = len(edges), len(states)
    mark = [i for i,s in enumerate(states) if s[0] == lam[0]]
    unmark = [i for i,s in enumerate(states) if s[0] < lam[0]]
    f = [0]*n
    f[bot] = 1
    cross = []
    while any(f):
        z = sweep(f,edges)
        cross.append([z[i] for i in mark])
        for i in mark:
            z[i] = 0
        f = [v-u for u,v in zip(f,z)]
    g = [0]*n
    g[top] = 1
    h = [0]*m
    counts = [0]*(m+1)
    b = 0
    while any(g):
        active = [(i,g[j]) for i,j in enumerate(mark) if g[j]]
        for a,row in enumerate(cross[:m-b]):
            c = sum(row[i]*v for i,v in active)
            counts[a+b+1] += c
            w = (-1)**(a+b)*comb(a+b,a)*c
            for q in range(a+1):
                h[b+q] += (-1)**q*comb(a,q)*w
        z = sweep(g,edges,True)
        for i in unmark:
            z[i] = 0
        g = [v-u for u,v in zip(g,z)]
        b += 1
    while h and not h[-1]:
        h.pop()
    assert counts[1] == 1 and counts[2] == n-2
    assert sum(F(v,i+1) for i,v in enumerate(h)) == sum(
        F((-1)**(k-1)*counts[k], k) for k in range(1,m+1))
    return h, n, counts

def hook(lam,mu,p,r):
    w = lam[0]
    if not r:
        return (w+p,)+lam[1:], mu
    return (tuple(w+r-i+(p if i == 0 else 0) for i in range(r))+lam,
            tuple(w+r-i-1 for i in range(r))+mu)

def normalized_moment(h,p,r):
    beta_ratio = F(1)
    ans = F(0)
    for i,hi in enumerate(h):
        ans += hi*beta_ratio
        beta_ratio *= F(p+i+1,p+r+i+2)
    return ans

for lam,mu in [((9,8,7,6,5,3,1),(5,3,1)),
               ((16,15,14,8,6,5,3,1),(9,8,7))]:
    h,n,counts = kernel(lam,mu)
    d = len(h)-1
    B = [sum(h[i]*comb(d-i,j-i) for i in range(j+1)) for j in range(d+1)]
    P = sp.Poly.from_list(h[::-1],x)
    Q = P
    endpoints = []
    for factor in (sp.Poly(x,x),sp.Poly(x-1,x)):
        mult = 0
        while Q.rem(factor).is_zero:
            Q = Q.exquo(factor)
            mult += 1
        endpoints.append(mult)
    roots = Q.intervals(inf=0,sup=1,eps=sp.Rational(1,2**24))
    print("core",lam,mu,"cells",len(counts)-1,"ideals",n,"degree",d,
          "endpoint multiplicities",endpoints,"interior roots",roots)
    print("nonzero coefficients in x^j(1-x)^(d-j):",[(j,v) for j,v in enumerate(B) if v])
    L0 = normalized_moment(h,0,0)
    p,r = 2,2
    extended = hook(lam,mu,p,r)
    L = normalized_moment(h,p,r)/((p+r+1)*comb(p+r,r))
    direct = direct_linear(*extended)
    print("L(0,0)",L0,"L(2,2)",L,"direct",direct,"hook",extended,flush=True)
    assert L == direct
    if not roots and P.eval(sp.Rational(1,2)) > 0:
        continue
    # Rational samples from every root-free component; no floating point.
    gaps = [sp.Rational(0)] + [z for ((l,u),_) in roots for z in (l,u)] + [sp.Rational(1)]
    for left,right in zip(gaps[::2],gaps[1::2]):
        t = (left+right)/2
        if left < right and P.eval(t) < 0:
            a,b = int(t.p),int(t.q)
            k = 1
            while normalized_moment(h,k*a,k*(b-a)) >= 0:
                k *= 2
            p,r = k*a,k*(b-a)
            print("NEGATIVE: point",t,"K(point)",P.eval(t),"p,r",p,r,
                  "L/Beta(p+1,r+1)",normalized_moment(h,p,r),flush=True)
            break
```
