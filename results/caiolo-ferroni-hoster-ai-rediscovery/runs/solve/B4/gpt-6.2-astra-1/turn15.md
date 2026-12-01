```python
from math import comb, gcd
from functools import lru_cache
import random,time

@lru_cache(None)
def gaussian(n,k,q):
    if k==0 or k==n:return 1
    return gaussian(n-1,k-1,q)+q**k*gaussian(n-1,k,q)
def PG(r,q):
    return list(range(r+1)),[{j:gaussian(i,j,q) for j in range(i+1)} for i in range(r+1)]
def U(r,n):
    return list(range(r+1)),[{i:1}|{j:comb(i if i<r else n,j) for j in range(i)} for i in range(r+1)]
def fiber(A,B,w,q):
    # A represented over F_q. All fibers of A outside W, and a generic
    # orientation of B inside W over an infinite extension, no other points.
    R,D=A;T,E=B
    types=[(0,0,b) for b in range(len(T))]+[(k,a,b) for k in range(w+1)
        for a in range(1,len(R)) for b in range(len(T)) if k+T[b]<w or (k==w and b==len(T)-1)]
    idx={t:i for i,t in enumerate(types)};r=[];rows=[]
    for k,a,b in types:
        r.append(R[a]+(w if k==w and a else k+T[b]))
        d={idx[0,0,j]:c for j,c in E[b].items()}
        if a:
            for s in range(k+1):
                for f,m in D[a].items():
                    if f:
                        v=m*gaussian(k,s,q)*q**((k-s)*R[f])
                        for j,c in E[b].items():
                            if (s,f,j) in idx:d[idx[s,f,j]]=c*v
        rows.append(d)
    return r,rows
def trunc(A,t):
    r,D=A
    if t==r[-1]:return A
    ids=[i for i in range(len(r)) if r[i]<t]+[len(r)-1];idx={v:i for i,v in enumerate(ids)}
    return [r[i] for i in ids[:-1]]+[t],[{idx[k]:v for k,v in D[i].items() if k in idx} for i in ids]
def calc(A):
    r,D=A;B=[];H=[]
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
random.seed(7136);start=time.monotonic();n=0;best=(1e99,None)
while time.monotonic()-start<180:
    b=random.randint(0,7);Q=2**random.choice([1,2,4,8,16,32]);B=PG(b,Q);desc=('PG',b,Q)
    for it in range(4):
        p=random.randint(1,7);q=2**random.choice([1,2,4,8,16])
        w=B[0][-1]+random.choice([0,0,1,2])
        if w==0:w=1
        if w+p>17 or (w+1)*p*len(B[0])>1200:break
        A=PG(p,q)
        B=fiber(A,B,w,q);desc=('fiber',p,q,desc,w)
        if random.randrange(6)==0:
            k=random.randrange(1,B[0][-1]+1);B=trunc(B,k);desc=('T',desc,k)
        if B[0][-1]<5:continue
        h,g=calc(B);n+=1
        if not rr(g):
            print("COUNTEREXAMPLE:",desc,h,g);raise SystemExit
        d=len(g)-1
        for i in range(1,d):
            if g[i-1]*g[i+1]:
                v=g[i]**2*i*(d-i)/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
                if v<best[0]:best=v,(desc,i)
print("checked",n,"best Newton ratio",best)
```
