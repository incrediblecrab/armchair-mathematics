```python
from math import comb, gcd
from functools import lru_cache
import random, time

@lru_cache(None)
def gb(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# A row represents a class of flats. Mark one or two distinguished
# points; retain their membership mask and the mask of marked coloops
# of the restriction to this flat. For PG, a marked point can be such
# a coloop only at rank 1; for U, every proper flat is independent.
def block(r,q,isPG):
    N=(q**r-1)//(q-1) if isPG else q
    types=[]
    def count(f,s,j,t):
        if t & ~s:return 0
        n=(q**f-1)//(q-1) if isPG else (N if f==r else f)
        v=0
        for extra in range(4):
            if extra & ~(s^t):continue
            k=(t|extra).bit_count()
            if k>j:continue
            z=(gb(f-k,j-k,q) if isPG else (1 if j==r else comb(n-k,j-k))) if k<=f else 0
            v+=(-1)**extra.bit_count()*z
        return v
    for f in range(r+1):
        for s in range(4):
            if count(r,3,f,s):types.append((f,s))
    R=[f for f,s in types]
    D=[{i:v for i,(j,t) in enumerate(types) if j<=f and (v:=count(f,s,j,t))} for f,s in types]
    return R,D,[s for f,s in types],[s if (f==1 if isPG else f<r or N==r) else 0 for f,s in types]

def project(A,ids):
    r,D,s,c=A; ix={j:i for i,j in enumerate(ids)}
    return [r[i] for i in ids],[{ix[j]:v for j,v in D[i].items() if j in ix} for i in ids],[s[i] for i in ids],[c[i] for i in ids]
def connect(A,B,star,delete):
    r,D,s,c=A; f,E,t,b=B
    # In A bit 0 is the active point. In B bit 0 is glued to A;
    # pass either that same point or the other point to the next step.
    ids=[(i,j) for i in range(len(r)) for j in range(len(f)) if not ((s[i]^t[j])&1)]
    ix={p:k for k,p in enumerate(ids)}
    R=[r[i]+f[j]-(s[i]&1) for i,j in ids]
    DD=[{ix[u,v]:a*z for u,a in D[i].items() for v,z in E[j].items() if (u,v) in ix} for i,j in ids]
    S=[(t[j]>>(not star))&1 for i,j in ids]
    C=[(c[i]&b[j]&1) if star else (b[j]>>1)&1 for i,j in ids]
    A=R,DD,S,C
    if delete:
        # The closure embedding of the deletion omits precisely those
        # flats in which the deleted point is a coloop. Stop gluing here.
        A=project(A,[k for k,(i,j) in enumerate(ids) if not (c[i]&b[j]&1)])
    return A
def trunc(A,k):
    r,D,s,c=A
    if k==r[-1]:return A
    R,DD,S,C=project(A,[i for i in range(len(r)) if r[i]<k]+[len(r)-1])
    R[-1]=k;return R,DD,S,C

def calc(A):
    r,D,_,_=A;B=[];H=[]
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
def factor():
    r=random.randint(2,7);pg=random.randrange(3)!=0
    q=random.choice([2,4,8,64,1024,65536]) if pg else r+random.choice([1,4,100,10000])
    return block(r,q,pg),('PG' if pg else 'U',r,q)
random.seed(2701)
start=time.monotonic();n=0;best=(1e99,None)
while time.monotonic()-start<180:
    A,desc=factor()
    for _ in range(4):
        B,bd=factor()
        if len(A[0])*len(B[0])>1700:break
        star=random.randrange(2);delete=random.random()<.30
        A=connect(A,B,star,delete);desc=('connect',desc,bd,star,delete)
        r=A[0][-1]
        k=random.randint(min(r,5),r) if random.randrange(3)==0 else r
        C=trunc(A,k)
        if k>=5:
            h,g=calc(C);n+=1
            if not rr(g):
                print("COUNTEREXAMPLE:",desc,k,h,g,flush=True);raise SystemExit
            d=len(g)-1
            for i in range(1,d):
                if g[i-1]*g[i+1]:
                    m=g[i]**2*i*(d-i)/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
                    if m<best[0]:best=(m,(desc,k,i))
        if delete:break
print("checked",n,"best Newton ratio",best)
```
