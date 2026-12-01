```python
from math import comb,gcd
from functools import lru_cache
import random,time
@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def pg(r,q):
    return list(range(r+1)),[(q**i-1)//(q-1) for i in range(r+1)],[{j:gb(i,j,q) for j in range(i+1)} for i in range(r+1)]
def uni(r,n):
    return list(range(r+1)),list(range(r))+[n],[{j:comb(i if i<r else n,j) for j in range(i)}|{i:1} for i in range(r+1)]
def trunc(A,k):
    r,s,D=A
    if k==r[-1]:return A
    ids=[i for i in range(len(r)) if r[i]<k]+[len(r)-1];idx={v:i for i,v in enumerate(ids)}
    return [r[i] for i in ids[:-1]]+[k],[s[i] for i in ids],[{idx[t]:v for t,v in D[i].items() if t in idx} for i in ids]
def fp(A,B):
    r,s,D=A; f,t,V=B; w=r[-1];cap=w+f[-1]-1
    # Counts of y-subsets spanning a fixed flat of type i in B.
    span=[]
    for i,d in enumerate(V):
        a=[comb(t[i],y) if f[i]<=y<=t[i] else 0 for y in range(cap+1)]
        for j,c in d.items():
            if j<i:
                for y in range(f[i],min(cap,t[j])+1):a[y]-=c*span[j][y]
        span.append(a)
    counts={}
    for i,d in enumerate(V):
        for h in range(1,w+1):
            z=[0]*(cap+1)
            for j,c in d.items():
                for y in range(f[j],min(cap,t[j],f[j]+h-1)+1):z[y]+=c*span[j][y]
            counts[i,h]=z
    rr=[];ss=[];dd=[];ix={}
    for a in range(len(r)-1):
        for y,num in enumerate(counts[len(f)-1,w-r[a]]):
            if not num:continue
            k=ix[a,y]=len(rr)
            rr.append(r[a]+y);ss.append(s[a]+y)
            dd.append({ix[b,z]:v*comb(y,z) for b,v in D[a].items() for z in range(y+1)})
    m=len(rr)
    for i,d in enumerate(V):
        row={m+j:v for j,v in d.items()}
        for a,v in D[-1].items():
            if a<len(r)-1:
                for y,num in enumerate(counts[i,w-r[a]]):
                    if num:row[ix[a,y]]=v*num
        dd.append(row);rr.append(w+f[i]);ss.append(s[-1]+t[i])
    return rr,ss,dd

def calc(A):
    r,_,D=A;B=[];H=[]
    for i,d in enumerate(D):
        b={i:1}
        for j,c in d.items():
            if j<i:
                for t,v in B[j].items():b[t]=b.get(t,0)-v*c
        B.append(b)
        h=[abs(b[0])]+[0]*max(0,r[i]-1);dh=[0]*(len(h)+1)
        for j,v in b.items():
            gap=r[i]-r[j]
            if gap>=2 and v:
                for k,c in enumerate(H[j]):
                    z=c*abs(v);dh[k+1]+=z;dh[k+gap]-=z
        z=0
        for k in range(len(h)): z+=dh[k];h[k]+=z
        H.append(h)
    h=H[-1]; g=[]; a=h.copy(); d=len(a)-1
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for j in range(d-2*i+1):a[j+i]-=v*comb(d-2*i,j)
    assert not any(a) and min(g)>=0,(h,g)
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
def factor(k):
    if random.randrange(2):
        q=random.choice([2,4,8,31,257,65536]);return pg(k,q),('PG',k,q)
    q=k+random.choice([0,2,20,1000,65536]);return uni(k,q),('U',k,q)
random.seed(76123);start=time.monotonic();n=0;best=(1e99,None)
while time.monotonic()-start<180:
    A,desc=factor(random.randint(1,8))
    for it in range(4):
        k=random.randint(1,7);B,s=factor(k)
        if random.randrange(2):A,B=B,A;desc,s=s,desc
        if len(A[0])*(A[0][-1]+B[0][-1])>1600:break
        A=fp(A,B);desc=('fp',desc,s)
        if random.randrange(4)==0:
            t=random.randint(min(5,A[0][-1]),A[0][-1]);A=trunc(A,t);desc=('T',desc,t)
        if A[0][-1]<5:continue
        h,g=calc(A);n+=1
        if not rr(g):
            print("COUNTEREXAMPLE:",desc,h,g);raise SystemExit
        d=len(g)-1
        for i in range(1,d):
            if g[i-1]*g[i+1]:
                v=g[i]**2*i*(d-i)/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
                if v<best[0]:best=v,(desc,i)
        if len(A[0])>200 or A[0][-1]>16:break
print("checked",n,"best Newton ratio",best)
```
