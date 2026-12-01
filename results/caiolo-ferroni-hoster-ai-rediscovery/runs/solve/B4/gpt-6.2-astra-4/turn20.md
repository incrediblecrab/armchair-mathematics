```python
from math import comb,log
from functools import cache
import random,time,numpy as np,sympy as sp
z=sp.Symbol("z");rng=random.Random(74192)
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if n==k or k==0:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def K(d):return tuple((-1)**(d+i+1)*comb(d-i,i) for i in range(d//2+1))
def calc(R,row):
    f=[0]*(R//2+1)
    for i,g,c in row:
        for j,b in enumerate(g):
            v=b*c
            for k,a in enumerate(K(R-i)):f[j+k]+=v*a
    return tuple(f)
def setup(q):
    @cache
    def middles(A,B,C,T):
        # Remove the central common space first. Then L,R are disjoint.
        out=[]
        for t in range(T+1):
            for a in range(A+1):
                for c in range(C+1):
                    for h in range(min(A-a,C-c)+1):
                        # graph of an isomorphism between h-subspaces in L/a and R/c
                        v=G(T,t,q)*G(A,a,q)*G(C,c,q)*G(A-a,h,q)*G(C-c,h,q)
                        for i in range(h):v*=q**h-q**i
                        for b in range(B+1):
                            v2=G(B,b,q)*q**((A+C-a-c-h)*b+(T-t)*(a+c+h+b))
                            out.append((a,t,b+h,c,v*v2))
        return out
    @cache
    def row(D):
        l,A,T,B,C,r=D;out=[]
        for a,t,b,c,v in middles(A,B,C,T):
            for i in range(l+1):
                v1=v*G(l,i,q)*q**((A+T-a-t)*i)
                for j in range(r+1):
                    d=(i,a,t,b,c,j)
                    if d!=D:
                        v2=G(r,j,q)*q**((C+T-c-t)*j)
                        out.append((sum(d),f(d),v1*v2))
        return out
    @cache
    def f(d):
        return calc(sum(d),row(d)) if any(d) else (1,)
    def h(d,R):
        rr=[v for v in row(d) if v[0]<R]
        return calc(R+1,rr+[(R,calc(R,rr),1)])[1:]
    return h
def score(g):
    if len(g)==3:return 4*g[0]*g[2]/g[1]**2
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
    a=np.roots(np.exp(h[::-1]))
    if np.any(np.abs(a.imag)>1.e-7*np.maximum(1e-250,abs(a))):
        p=sp.Poly.from_list(g[::-1],z).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():return 2
        return 0
    a=sorted(abs(a))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(a,a[1:]) if v)
best={};t0=time.time();ct=0
for q in [2,257,2**32,7]:
    H=setup(q)
    for i in range(1100):
        N=rng.randrange(6,17);cuts=[0]+sorted(rng.choices(range(N+1),k=5))+[N]
        D=tuple(b-a for a,b in zip(cuts,cuts[1:]))
        if not (D[0] and D[5] and D[1] and D[4]):continue
        for R in range(max(5,N-3),N+1):
            g=H(D,R);v=score(g);ct+=1
            if v>1:print('FOUND',q,D,R,g);raise SystemExit
            if R not in best or v>best[R][0]:best[R]=(v,q,D)
        if time.time()-t0>235:break
    if time.time()-t0>235:break
print(ct,best)
```
