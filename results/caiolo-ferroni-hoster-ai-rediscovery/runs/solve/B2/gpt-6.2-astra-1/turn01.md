```python
from math import comb
from functools import lru_cache
import sympy as sp
x=sp.Symbol("x")

@lru_cache(None)
def gauss(n,k,q):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

# A row for t consists of (s, number of flats of type s below one t).
# Each row includes the diagonal. All types have a well-defined rank.
def evaluate(R,L,top):
    order=sorted(R,key=R.get)
    inv={}; H={}
    for t in order:
        row={t:1}
        for z,n in L[t].items():
            if z!=t and n:
                for s,c in inv[z].items():
                    row[s]=row.get(s,0)-n*c
        inv[t]=row
        a=[0]*max(1,R[t])
        for s,c in row.items():
            w=(-1)**(R[t]-R[s])*c
            assert w>=0
            if R[s]==0: a[0]+=w
            if s!=t and w:
                for j,h in enumerate(H[s]):
                    for i in range(1,R[t]-R[s]):
                        a[i+j]+=h*w
        H[t]=a
        assert a==a[::-1], (t,a)
    return H[top]

def gamma(a):
    d=len(a)-1; out=[]
    for i in range(d//2+1):
        out.append(a[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(out)))
    return out

def nonreal(g):
    p=sp.Poly.from_list(list(reversed(g)),x)
    p=p.sqf_part()
    return p.count_roots(-sp.oo,sp.oo)!=p.degree()

def geom_free(d,N,r,q,projective_family=False):
    types=[(i,j) for i in range(d+1) for j in range(min(r,N+1)) if i+j<r]
    R={t:sum(t) for t in types}; L={}
    for t in types:
        a,b=t; L[t]={(i,j):gauss(a,i,q)*comb(b,j) for i,j in types if i<=a and j<=b}
    top='T'; R[top]=r
    L[top]={t:gauss(d,t[0],q)*comb(N,t[1]) for t in types}
    L[top][top]=1
    if projective_family:
        assert d==6 and r==7
        c=q**6*comb(N,4)
        L[top][2,4]-=c*gauss(3,2,q)
        L[top][3,3]-=c*4
        R['B']=6; L[top]['B']=c
        L['B']={t:gauss(3,t[0],q)*comb(4,t[1]) for t in types
                if sum(t)<6 and t[0]<=3 and t[1]<=4}
        L['B']['B']=1
    return evaluate(R,L,top)

for q in (2,3,7,31,97,512):
    a=geom_free(6,q**3,7,q,True)
    g=gamma(a);print("C",q,nonreal(g),[float(v/g[0]) for v in g])
for d in (3,5,8,12):
    for q in (2,7,101):
        for N in (1,3,q,q**2,q**3,q**4):
            for r in (5,7,9,11):
                if d+N<r: continue
                a=geom_free(d,N,r,q); g=gamma(a)
                if nonreal(g): print("FOUND",d,N,r,q,a)
print("done")
```
