```python
from math import comb, log, exp
from functools import cache
import numpy as np

@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    k=min(k,n-k)
    if not k:return 1
    a=b=1
    for i in range(k):
        a*=q**(n-i)-1;b*=q**(k-i+1)-1
    return a//b

def calc(R,terms):
    if not R:return (1,), (1,)
    f=[0]*(R+1);h=[0]*R
    for j,N,p in terms:
        s=R-j;N*=(-1)**(s+1)
        for i,b in enumerate(p):
            x=b*N
            for t in range(i,i+s):h[t]+=x
            f[i+s]+=x
    for i,a in enumerate(h):f[i]+=a
    return tuple(f),tuple(h)

@cache
def pg(j,q):
    return calc(j,((k,G(j,k,q),pg(k,q)[0]) for k in range(j)))

def fn(q,e,c):
    Q=q**e
    @cache
    def span(k,j):
        if j<k or j>k*e:return 0
        return G(k*e,j,q)-sum(G(k,i,Q)*span(i,j) for i in range(k))
    @cache
    def lift(n,R):
        def terms():
            for j in range(R):
                N=sum(G(n,k,Q)*span(k,j) for k in range(max(0,j-c+1),min(n,j)+1))
                if N:yield j,N,pg(j,q)[0]
            for k in range(min(n,R-c-1)+1):
                if (e-1)*k>=c:yield c+k,G(n,k,Q),lift(k,c+k)[0]
        return calc(R,terms())
    return lift

def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    return g
def margin(g):
    k=len(g)-1;l=(log(g[0])-log(g[-1]))/k
    z=np.roots([exp(log(a)-log(g[0])+l*j) for j,a in reversed(list(enumerate(g)))])
    sep=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return float(-sep if any(abs(a.imag)>abs(a)*1e-6 for a in z) else sep)

best={}
for q,e in [(2,2),(2,3),(2,8),(3,2),(7,3),(101,2),(101,4),(257,8)]:
 for c in range(1,13):
    lift=fn(q,e,c)
    for n in range(3,19):
     T=min(n+c,e*n)
     for r in range(max(5,T-4),T+1):
        h=lift(n,r)[1];g=gamma(h);m=margin(g)
        if r not in best or m<best[r][0]:best[r]=(m,(q,e,c,n))
        if m<0:
            import sympy as sp
            x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x).primitive()[1]
            if sum(t for _,t in p.intervals())<p.degree():
                print("candidate",r,q,e,c,n,h);raise SystemExit
print({r:round(z[0],5) for r,z in best.items()})
```
