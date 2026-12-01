```python
from math import comb,gcd
from functools import lru_cache
import random,time
from collections import defaultdict

# Separately, a provable class: for paving M, sum over hyperplanes of the
# augmented uniform gamma of rank r-1, minus the rank-(r-1) truncation's
# augmented gamma, gives gamma(H*_M) by flag inclusion-exclusion. The
# binomial weights in Prop.6.10 stay positive because (r-1)-subsets
# partition by their closure and C(h-k-1,r-2-k)/C(h,r-1) decreases in h.

@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# (flat ranks, cardinalities, rows counting contained flats by type).
def pg(r,q):
    return list(range(r+1)),[(q**i-1)//(q-1) for i in range(r+1)],[{j:gb(i,j,q) for j in range(i+1)} for i in range(r+1)]
def u(r,n):
    ns=list(range(r))+[n]
    return list(range(r+1)),ns,[{j:comb(ns[i],j) for j in range(i)}|{i:1} for i in range(r+1)]
def prod(A,B):
    r,s,D=A;p,t,E=B;m=len(p)
    return [i+j for i in r for j in p],[a+b for a in s for b in t],[{i*m+j:v*w for i,v in d.items() for j,w in e.items()} for d in D for e in E]
def tr(A,k):
    r,s,D=A
    if k>=r[-1]:return A
    ids=[i for i,v in enumerate(r) if v<k]+[len(r)-1];ix={i:j for j,i in enumerate(ids)}
    return [r[i] for i in ids[:-1]]+[k],[s[i] for i in ids],[{ix[j]:v for j,v in D[i].items() if j in ix} for i in ids]
def elong(A,k):
    r,s,D=A
    if s[-1]-r[-1]<k:return u(s[-1],s[-1])
    hi=[i for i in range(len(r)) if s[i]-r[i]>=k]
    cap=r[-1]+k-1
    span=[]
    for i,d in enumerate(D):
        v=[comb(s[i],j) if r[i]<=j<=s[i] else 0 for j in range(cap+1)]
        for t,c in d.items():
            if t==i:continue
            for j in range(r[i],min(cap,s[t])+1):v[j]-=c*span[t][j]
        span.append(v)
    # All non-high flats are independent of nullity < k before elongation.
    rr=list(range(cap+1));ss=rr.copy()
    dd=[{j:comb(i,j) for j in range(i+1)} for i in rr]
    ix={i:len(rr)+j for j,i in enumerate(hi)}
    for i in hi:
        row=defaultdict(int)
        for t,c in D[i].items():
            if t in ix:row[ix[t]]=c
            for j in range(r[t],min(cap,s[t],r[t]+k-1)+1):
                row[j]+=c*span[t][j]
        dd.append({j:v for j,v in row.items() if v});rr.append(r[i]+k);ss.append(s[i])
    return rr,ss,dd
def calc(A):
    r,s,D=A;B=[];H=[]
    for i,d in enumerate(D):
        b=defaultdict(int);b[i]=1
        for j,c in d.items():
            if j<i:
                for t,v in B[j].items():b[t]-=v*c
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
random.seed(723)
start=time.monotonic();n=0;best=(1e99,None)
while n<6000 and time.monotonic()-start<180:
    k=random.randint(2,9);q=random.choice([2,4,8,31,257])
    A=pg(k,q);desc=('PG',k,q)
    for it in range(random.randint(2,7)):
        k=random.randint(1,4);mode=random.randrange(5)
        if mode<3:
            A=elong(A,k);desc=('elong',desc,k)
        elif mode==3:
            t=random.randint(2,A[0][-1]);A=tr(A,t);desc=('T',desc,t)
        else:
            v=random.choice([2,4,16]);A=prod(A,pg(k,v));desc=('*',desc,('PG',k,v))
        if A[0][-1]>=5:
            h,g=calc(A);n+=1
            if not rr(g):
                print("COUNTEREXAMPLE:",desc,h,g);raise SystemExit
            d=len(g)-1
            for i in range(1,d):
                if g[i-1]*g[i+1]:
                    m=g[i]**2*i*(d-i)/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
                    if m<best[0]:best=(m,(desc,i))
        if A[0][-1]>=19 or len(A[0])>150:break
print("checked",n,"best Newton ratio",best)
```
