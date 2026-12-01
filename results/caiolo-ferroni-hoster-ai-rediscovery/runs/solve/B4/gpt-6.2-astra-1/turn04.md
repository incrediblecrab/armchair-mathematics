```python
from math import comb,gcd
from functools import lru_cache
import random,time
@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# D counts subflats; B=D^{-1}. The row order is a linear extension.
def inv(D):
    B=[]
    for i,d in enumerate(D):
        b={i:1}
        for j,c in d.items():
            if j<i:
                for k,v in B[j].items(): b[k]=b.get(k,0)-c*v
        B.append(b)
    return B
def u(r,n):
    D=[{j:comb(i if i<r else n,j) for j in range(i)}|{i:1} for i in range(r+1)]
    return list(range(r+1)),D
def cone(A,t,q,aff):
    # All affine fibers of A under a linear quotient with t-dimensional kernel.
    # aff=0 includes the entire projectivized kernel; aff=1 deletes it.
    r,D=A
    ids=[(k,i) for k in range(t+1) for i in range(len(r)) if not(aff and i==0 and k)]
    ix={a:j for j,a in enumerate(ids)}
    return ([k+r[i] for k,i in ids],
            [{ix[j,h]:gb(k,j,q)*c*q**((k-j)*r[h]) for j in range(k+1)
              for h,c in D[i].items() if (j,h) in ix} for k,i in ids])
def tr(A,k):
    r,D=A
    ids=[i for i,v in enumerate(r) if v<k]+[len(r)-1];ix={i:j for j,i in enumerate(ids)}
    return [r[i] for i in ids[:-1]]+[k],[{ix[j]:v for j,v in D[i].items() if j in ix} for i in ids]
def prod(A,B):
    r,D=A;s,E=B;m=len(s)
    return [i+j for i in r for j in s],[{i*m+j:v*w for i,v in d.items() for j,w in e.items()} for d in D for e in E]
def evaluate(A):
    r,D=A;B=inv(D);H=[]
    for i,b in enumerate(B):
        h=[abs(b[0])]+[0]*max(0,r[i]-1);dh=[0]*(len(h)+1)
        for j,v in b.items():
            gap=r[i]-r[j]
            if gap>=2:
                for k,c in enumerate(H[j]):
                    z=c*abs(v);dh[k+1]+=z;dh[k+gap]-=z
        z=0
        for k in range(len(h)): z+=dh[k];h[k]+=z
        H.append(h)
    h=H[-1]; g=[]; a=h.copy(); d=len(a)-1
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for j in range(d-2*i+1):a[j+i]-=v*comb(d-2*i,j)
    assert not any(a)
    return h,g
def rr(g):
    a=g[::-1]
    while a and not a[0]: a.pop(0)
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
random.seed(1806)
start=time.monotonic();n=0;best=(1e99,None)
while time.monotonic()-start<210:
    k=random.randint(1,8);v=k+random.choice([0,1,3,7,30]);A=u(k,v);s=('U',k,v)
    for it in range(random.randint(1,5)):
        k=random.randint(1,min(6,16-A[0][-1]))
        if random.random()<.77:
            q=random.choice([2,3,4,8,16,64,256,65536])
            aff=random.randrange(2);A=cone(A,k,q,aff);s=('cone',s,k,q,aff)
        else:
            v=k+random.choice([0,1,15]);A=prod(A,u(k,v));s=('*',s,('U',k,v))
        if A[0][-1]>7 and random.random()<.35:
            k=random.randint(5,A[0][-1]-1);A=tr(A,k);s=('T',s,k)
        if A[0][-1]>=5:
            h,g=evaluate(A);n+=1
            if not rr(g):
                print("CANDIDATE (field compatibility to verify):",s,h,g,flush=True);raise SystemExit
            d=len(g)-1
            for i in range(1,d):
                if g[i-1]*g[i+1]:
                    m=(g[i]**2*i*(d-i))/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
                    if m<best[0]:best=(m,(s,i))
        if A[0][-1]>=16 or len(A[0])>200:break
print("Checked",n,"best Newton ratio",best)
```
