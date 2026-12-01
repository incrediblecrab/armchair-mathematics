```python
from math import comb,gcd
from functools import lru_cache
import random,time
@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# Upper transition counts; each i-flat has U[i,j] supersets of type j.
def pg(r,q):
    return list(range(r+1)),[{j:gb(r-i,j-i,q) for j in range(i,r+1)} for i in range(r+1)]
def uni(r,n):
    return list(range(r+1)),[{j:comb(n-i,j-i) for j in range(i,r)}|{r:1} for i in range(r+1)]
def lift(A,B,w,q):
    # All fibers outside W over the points of A; exactly B inside W.
    ra,U=A;rb,V=B
    types=[(-1,b) for b in range(len(rb))]+[(k,a) for k in range(w+1) for a in range(1,len(ra))]
    idx={t:i for i,t in enumerate(types)}
    r=[];rows=[]
    for j,g in types:
        pure=j<0
        row={idx[-1,b]:v for b,v in V[g].items()} if pure else {}
        if pure:j,a=rb[g],0
        else:a=g
        r.append(j+ra[a])
        for k in range(j,w+1):
            c=gb(w-j,k-j,q)
            for f,m in U[a].items():
                if f:row[idx[k,f]]=c*m*q**((w-k)*(ra[f]-ra[a]))
        rows.append(row)
    return r,rows
def calc(A):
    r,U=A; I=[None]*len(r);Z=[None]*len(r)
    for i in range(len(r)-1,-1,-1):
        m={i:1}
        for j,c in U[i].items():
            if j>i:
                for k,v in I[j].items():m[k]=m.get(k,0)-c*v
        I[i]=m
        z=[0]*(r[-1]-r[i]+1);z[0]=int(i==len(r)-1)
        for j,v in m.items():
            d=r[j]-r[i]
            if d>=2:
                for t,c in enumerate(Z[j]):
                    if c:
                        for k in range(1,d):z[t+k]+=abs(v)*c
        Z[i]=z
    h=[0]*r[-1]
    for j,v in I[0].items():
        for t,c in enumerate(Z[j][:len(h)]):h[t]+=abs(v)*c
    d=len(h)-1;a=h.copy();g=[]
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for k in range(d-2*i+1):a[i+k]-=v*comb(d-2*i,k)
    assert not any(a)
    return h,g
def rr(g):
    a=g[::-1]
    while a and not a[0]:a.pop(0)
    if len(a)<=2:return True
    b=[v*(len(a)-1-i) for i,v in enumerate(a[:-1])]
    while len(b)>1:
        h=a
        for _ in range(2):
            c=h[0];h=[v*b[0]-(b[i]*c if i<len(b) else 0) for i,v in enumerate(h)][1:]
            t=gcd(*h) if h else 1
            if t>1:h=[v//t for v in h]
        if h[0]>=0:
            if not h[0]:
                import sympy as sp
                p=sp.Poly.from_list(g[::-1],sp.Symbol('x'))
                return sum(k*f.count_roots(-sp.oo,0) for f,k in p.sqf_list()[1])==p.degree()
            return False
        a,b=b,[-v for v in h]
    return True
def block(k):
    if not k:return pg(0,2),('empty',)
    e=random.choice([1,2,4,8,16])
    if random.randrange(3):return pg(k,2**e),('PG',k,e)
    n=random.choice([0,2,8,100])+k
    return uni(k,n),('U',k,n)
random.seed(7337);start=time.monotonic();n=0;best=(1e99,None)
assert calc(uni(3,4))[0]==[3,11,3]
while time.monotonic()-start<180:
    A,desc=block(random.randint(1,8))
    for it in range(4):
        b=random.randint(0,6);B,s=block(b)
        if b and random.randrange(2):A,B=B,A;desc,s=s,desc
        w=B[0][-1]+random.choice([0,0,1,2])
        if not w or w+A[0][-1]>17:break
        q=2**random.choice([1,2,4,8,16,32])
        A=lift(A,B,w,q);desc=('lift',desc,s,w,q)
        if A[0][-1]<5:continue
        h,g=calc(A);n+=1
        if not rr(g):
            print("CANDIDATE (field sizes must be compatible):",desc,h,g);raise SystemExit
        d=len(g)-1
        for i in range(1,d):
            if g[i-1]*g[i+1]:
                v=g[i]**2*i*(d-i)/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
                if v<best[0]:best=v,(desc,i)
        if len(A[0])>150:break
print("checked",n,"best Newton ratio",best)
```
