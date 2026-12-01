```python
from math import comb,gcd
from functools import lru_cache
import random,time
@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def pg(r,q):
    return list(range(r+1)),[{j:gb(r-i,j-i,q) for j in range(i,r+1)} for i in range(r+1)]
def uni(r,n):
    return list(range(r+1)),[{j:comb(n-i,j-i) for j in range(i,r)}|{r:1} for i in range(r+1)]
def lift(A,B,w,q):
    ra,U=A;rb,V=B
    types=[(-1,b) for b in range(len(rb))]+[(k,a) for k in range(w+1) for a in range(1,len(ra))]
    idx={t:i for i,t in enumerate(types)};r=[];rows=[]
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
    r,U=A;N=len(r);I=[None]*N;Z=[None]*N;wrong=False
    for i in range(N-1,-1,-1):
        m={i:1}
        for j,c in U[i].items():
            if j>i:
                for k,v in I[j].items():m[k]=m.get(k,0)-c*v
        I[i]=m
        z=[0]*(r[-1]-r[i]+1);z[0]=int(i==N-1)
        dif=[0]*(len(z)+1)
        for j,v in m.items():
            d=r[j]-r[i]
            w=(-1)**d*v
            if w<0:wrong=True
            if d>=2:
                for t,c in enumerate(Z[j]):
                    if c:
                        dif[t+1]+=w*c;dif[t+d]-=w*c
        val=0
        for t in range(len(z)):val+=dif[t];z[t]+=val
        Z[i]=z
    h=[0]*r[-1]
    for j,v in I[0].items():
        for t,c in enumerate(Z[j][:len(h)]):h[t]+=(-1)**r[j]*v*c
    d=len(h)-1;a=h.copy();g=[]
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for k in range(d-2*i+1):a[i+k]-=v*comb(d-2*i,k)
    assert not any(a)
    return h,g,wrong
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
def trial(p,a,w,v,q):
    A=lift(lift(pg(3,4),pg(0,2),1,4),pg(0,2),2,v)
    B=lift(pg(p,a),A,w,q)
    h,g,b=calc(B)
    return rr(g),b
print("previous template, signed formula",trial(5,256,6,2**32,256))
for e in (2,4,8,16,32):
    print("compatible specialization",e,trial(5,2**e,6,2**e,2**e))
def factor(k,e):
    if not k:return pg(0,2),('empty',)
    if random.randrange(3):return pg(k,2**e),('PG',k,e)
    v=random.randint(k,max(k,min(2**e,32)+1)) if k>1 else 1
    return uni(k,v),('U',k,v)
random.seed(7136);start=time.monotonic();n=0;best=(1e99,None)
while time.monotonic()-start<180:
    e=random.choice([1,2,4,8]);A,desc=factor(random.randint(1,7),e)
    for it in range(5):
        e=min(64,e*random.choice([1,1,1,2,4]))
        b=random.randint(0,7);B,s=factor(b,random.choice([i for i in [1,2,4,8,16,32,64] if i<=e]))
        if b and random.randrange(2):A,B=B,A;desc,s=s,desc
        w=B[0][-1]+random.choice([0,0,0,1,2])
        if not w or w+A[0][-1]>18:break
        A=lift(A,B,w,2**e);desc=('lift',desc,s,w,e)
        if A[0][-1]<5:continue
        h,g,wrong=calc(A);n+=1
        assert not wrong
        if not rr(g):
            print("COMPATIBLE COUNTEREXAMPLE:",desc,h,g);raise SystemExit
        d=len(g)-1
        for i in range(1,d):
            if g[i-1]*g[i+1]:
                v=g[i]**2*i*(d-i)/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
                if v<best[0]:best=v,(desc,i)
        if len(A[0])>150:break
print("checked",n,"best Newton ratio",best)
```

