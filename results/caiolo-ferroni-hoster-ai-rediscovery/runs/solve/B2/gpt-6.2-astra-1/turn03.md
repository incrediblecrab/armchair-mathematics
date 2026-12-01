```python
from math import comb
from functools import lru_cache
import random, numpy as np
import sympy as sp

# A matroid is stored by lower-interval types in increasing rank order.
# T[t] = (rank, [(s, count)]); diagonal implicit.
def project(d,q):
    rows=[[1]]
    for n in range(1,d+1):
        a=rows[-1]
        rows.append([1]+[a[k-1]+q**k*a[k] for k in range(1,n)]+[1])
    return [(i,[(j,rows[i][j]) for j in range(i)]) for i in range(d+1)]

def prod(A,B,r,free=0):
    # truncate A + B + free coloops to r, never materializing the high ranks
    D=A[-1][0]+B[-1][0]+free
    assert 1<=r<=D
    ix={}; T=[]
    def add(i,j,k,is_top):
        ri,ai=A[i]; rj,bj=B[j]
        row=[]
        for u,nu in ai+[(i,1)]:
            for v,nv in bj+[(j,1)]:
                h=A[u][0]+B[v][0]
                for l in range(min(k,r-1-h)+1):
                    if (u,v,l) in ix:
                        row.append((ix[u,v,l],nu*nv*comb(k,l)))
        ix[i,j,k]=len(T)
        T.append((r if is_top else ri+rj+k,row))
    for i,(ri,_) in enumerate(A):
        for j,(rj,_) in enumerate(B):
            for k in range(min(free,r-1-ri-rj)+1):
                add(i,j,k,False)
    add(len(A)-1,len(B)-1,free,True)
    return T

def pol(T):
    inv=[]; H=[]
    for t,(r,L) in enumerate(T):
        row={t:1}
        for z,n in L:
            for s,c in inv[z].items():
                row[s]=row.get(s,0)-n*c
        inv.append(row)
        a=[0]*max(1,r)
        a[0]=(-1)**r*row.get(0,0)
        for s,c in row.items():
            d=r-T[s][0]
            if d<2 or not c: continue
            c*=(-1)**d
            for j,h in enumerate(H[s]):
                for i in range(1,d):
                    a[i+j]+=h*c
        H.append(a)
    return H[-1]

def gamma(a):
    d=len(a)-1; out=[]
    for i in range(d//2+1):
        out.append(a[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(out)))
    return out

def bad(a):
    g=gamma(a)
    assert a==a[::-1] and min(g)>=0
    while g[-1]==0 and len(g)>1: g.pop()
    if len(g)<3: return False
    if len(g)==3: return g[1]**2<4*g[0]*g[2]
    # Rescale variable to bring roots to reasonable sizes
    v=(g[0]/g[-1])**(1/(len(g)-1))
    roots=np.roots([(c/g[0])*v**j for j,c in enumerate(g)][::-1])
    if max(abs(z.imag)/(1+abs(z.real)) for z in roots)<1e-6: return False
    p=sp.Poly.from_list(g[::-1],sp.Symbol('x')).sqf_part()
    return p.count_roots(-sp.oo,sp.oo)<p.degree()

def run():
    rng=random.Random(236)
    one=project(0,2)
    for it in range(1400):
        d=rng.randint(2,8); q=rng.choice([2,5,101,10007])
        T=project(d,q); spec=[('P',d,q)]
        for t in range(rng.randint(2,4)):
            e=rng.choice([0,0,1,2,3,4,5,6])
            Q=rng.choice([2,7,97,1009,65537])
            f=rng.choice([0,1,2,5,19,10**rng.randint(2,12)])
            D=T[-1][0]+e+f
            r=rng.randint(min(D,4),min(D,12))
            T=prod(T,project(e,Q),r,f)
            spec.append((e,Q,f,r))
            if len(T)>700: break
            if r>=5:
                a=pol(T)
                if bad(a):
                    print("FOUND",spec,a,flush=True);return
    print("none")
run()
```
