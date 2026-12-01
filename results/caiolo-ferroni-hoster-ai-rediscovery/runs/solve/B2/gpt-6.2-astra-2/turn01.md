```python
from math import comb
from functools import lru_cache
from itertools import combinations
import sympy as sp
x=sp.symbols('x')
def subsets(S):
    return (t for k in range(len(S)+1) for t in combinations(S,k))
def gamma(r,alpha):
    out=[0]*((r-1)//2+1)
    for T in subsets(tuple(range(1,r-1))):
        if any(b==a+1 for a,b in zip(T,T[1:])): continue
        S=tuple(i for i in range(1,r) if i not in T)
        out[len(T)]+=sum((-1)**(len(S)-len(U))*alpha(U) for U in subsets(S))
    return out
def rr(g):
    p=sp.Poly.from_list(list(reversed(g)),x)
    return sum(k for _,k in p.intervals())==p.degree()
def klein(q,m=None):
    if m is None: m=(q*q+1)//2
    a=q**4;b=q**3*(q**3+q*q+q+1);c=q*q*(q*q+1)*(q*q+q+1)
    s=a*comb(m,2)+comb(m,3);v=m*q*q*(q*q+1)
    A={():1,(1,):a+m,(2,):b+a*m+comb(m,2),(3,):c+s,
       (1,2):q*b+2*(a*m+comb(m,2)),(1,3):q*q*c+v+3*s,
       (2,3):(q*q+q)*c+v*q*q+3*s,(1,2,3):q*(q*q+q)*c+2*v*q*q+6*s}
    return 4,A.__getitem__
def prod(M,N):
    r,A=M;s,B=N
    @lru_cache(None)
    def f(U):
        def rec(k,i,j,I,J):
            if k==len(U): return A(I)*B(J)
            t=U[k]
            return sum(rec(k+1,a,t-a,I+((a,) if i<a<r else ()),J+((t-a,) if j<t-a<s else ())) for a in range(max(i,t-s),min(r,t-j)+1))
        return rec(0,0,0,(),())
    return r+s,f
def gauss(n,k,q):
    if not 0<=k<=n:return 0
    z=1
    for i in range(k):
        z=z*(q**(n-i)-1)//(q**(i+1)-1)
    return z
def PG(d,q):
    @lru_cache(None)
    def f(U):
        n=d;c=1
        for a in reversed(U):
            c*=gauss(n,a,q);n=a
        return c
    return d,f
def free(n):
    @lru_cache(None)
    def f(U):
        m=n;c=1
        for a in reversed(U):c*=comb(m,a);m=a
        return c
    return n,f
for q in [3,11,97,1021]:
    M=klein(q)
    for r,A in [prod(M,M),prod(prod(M,M),free(1))]:
        for d in [7,r]:
            g=gamma(d,A)
            print(q,r,d,rr(g),[float(a/g[0]) for a in g])
```
