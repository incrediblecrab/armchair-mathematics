```python
from math import comb, gcd
from functools import lru_cache
import random, time

@lru_cache(None)
def gb(n,k,q):
    if not k or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# Start with a projective geometry of rank r, distinguish a rank-w subspace
# W, and insert a generically oriented rank-w configuration B in W.
# B may itself be of this form. Work over an infinite field of char. 2.
def pg(r,q):
    return list(range(r+1)),[{j:gb(i,j,q) for j in range(i+1)} for i in range(r+1)]
def uni(r,n):
    return list(range(r+1)),[{j:comb(i if i<r else n,j) for j in range(i)}|{i:1} for i in range(r+1)]
def graft(r,w,q,B):
    rb,db=B; top=len(rb)-1
    types=[(a,b,j) for a in range(w+1) for b in range(r-w+1)
           for j in range(top+1) if a+rb[j]<w or (a==w and j==top)]
    ix={t:i for i,t in enumerate(types)}
    cols=[]; ranks=[]
    for a,b,j in types:
        ranks.append(a+b+(0 if a==w else rb[j]))
        row={}
        for c in range(a+1):
            for d in range(b+1):
                n=gb(a,c,q)*gb(b,d,q)*q**((a-c)*d)
                for k,v in db[j].items():
                    t=(c,d,k)
                    if t in ix:row[ix[t]]=n*v
        cols.append(row)
    return ranks,cols
def calc(A):
    r,D=A; B=[];H=[]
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
random.seed(671)
start=time.monotonic();n=0;best=(1e99,None)
while time.monotonic()-start<180:
    w=random.randint(2,7); Q=2**random.randint(1,14)
    if random.randrange(3):B=pg(w,Q);desc=('PG',w,Q)
    else:B=uni(w,w+Q);desc=('U',w,w+Q)
    for it in range(3):
        q=2**random.randint(1,14); r=random.randint(max(5,w),min(14,w+6))
        if (r-w+1)*(w+1)*len(B[0])>1500:break
        B=graft(r,w,q,B);desc=('graft',r,w,q,desc)
        h,g=calc(B);n+=1
        if not rr(g):
            print("COUNTEREXAMPLE:",desc,h,g);raise SystemExit
        d=len(g)-1
        for i in range(1,d):
            if g[i-1]*g[i+1]:
                m=g[i]**2*i*(d-i)/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
                if m<best[0]:best=(m,(desc,i))
        w=r
print("checked",n,"best Newton ratio",best)
```
