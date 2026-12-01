```python
from math import comb, factorial
from functools import lru_cache
import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.domains import QQ

# Keep the size N of the same uniform factor symbolic until after the root test.
R, Y, M, V = ring("Y,M,V", QQ)
q, zero, one = Y+3, R.zero, R.one

@lru_cache(None)
def gaussian(n,k):
    if k==0 or k==n:
        return one
    return gaussian(n-1,k-1)+q**k*gaussian(n-1,k)

def choose(T,j):
    p=one
    for i in range(j):
        p=p*(T-i)
    return p.mul_ground(QQ(1,factorial(j)))

def compute(d,h):
    N=h+V
    geom=[(u,j) for u in range(d) for j in range(d-u)]+[(d,0)]
    states=sorted((u+j+t,u,j,t) for u,j in geom for t in range(h+1))
    gm=[choose(M,j) for j in range(d)]
    un=[choose(N,t) for t in range(h)]
    def lower(A,B):
        _,u,j,t=A
        _,v,k,b=B
        if t>b or (v<d and (u>v or j>k)):
            return zero
        if v==d:
            w=one if u==d else gaussian(d,u)*gm[j]
        else:
            w=gaussian(v,u)*comb(k,j)
        return w*(un[t] if b==h and t<h else comb(b,t))
    polys=[]
    H=[zero]*(d+h+1)
    for i,B in enumerate(states):
        s=B[0]
        F=[zero]*(s+1)
        if not s:
            F[0]=one
        for A,p in zip(states[:i],polys):
            a=A[0]
            if a==s:
                continue
            w=lower(A,B)
            if not w:
                continue
            gap=s-a
            if gap%2==0:
                w=-w
            for k,c in enumerate(p):
                e=w*c
                for l in range(k,k+gap+1):
                    F[l]=F[l]+e
        assert F==F[::-1]
        polys.append(F)
        gap=d+h-s
        w=lower(B,states[-1])*(-1)**gap
        for k,c in enumerate(F):
            H[k+gap]=H[k+gap]+w*c
    assert H.pop()==zero and H==H[::-1]
    g=[]
    for k in range((d+h-1)//2+1):
        g.append(H[k]-sum((c*comb(d+h-1-2*i,k-i) for i,c in enumerate(g)),zero))
    return g

Z=sp.Symbol("Z")
for d,h,off in [(7,2,1),(3,4,4)]:
    g=compute(d,h)
    print("rank",d+h,"ring Q[q-3,m,N-h]",flush=True)
    gaps=[g[i]**2-4*g[i-1]*g[i+1] for i in range(1,len(g)-1)]
    for name,seq in [("gamma",g),("Kurtz",gaps)]:
        for i,p in enumerate(seq,int(name=="Kurtz")):
            print(name,i,"positive/negative/constant",
                  sum(w>0 for w in p.values()),sum(w<0 for w in p.values()),
                  p.get((0,0,0),0),flush=True)
    def value(p,y,m,v):
        return sum(QQ.to_sympy(w)*y**a*m**b*v**c for (a,b,c),w in p.items())
    print("original q=3,m=3", [value(p,0,3,3+off-h) for p in g],flush=True)
    if any(w<0 for p in gaps for w in p.values()):
        from itertools import product
        terms=[[(int(w*factorial(d-1)*factorial(h-1)),a,b,c)
                for (a,b,c),w in p.items()] for p in g]
        for q0,m,v in product((3,4,5,7,9,16,31,127,1024),
                               (0,1,3,10,100,1000,10**5),(0,1,3,10,100,1000,10**5)):
            co=[sum(w*(q0-3)**a*m**b*v**c for w,a,b,c in t) for t in terms]
            if all(co[i]**2>4*co[i-1]*co[i+1] for i in range(1,len(co)-1)):
                continue
            P=sp.Poly.from_list(co[::-1],Z)
            if P.count_roots(-sp.oo,0)<P.sqf_part().degree():
                print("possible counterexample",d,h,q0,m,v+h,
                      [value(p,q0-3,m,v) for p in g],P.intervals(),flush=True)
                break
```
