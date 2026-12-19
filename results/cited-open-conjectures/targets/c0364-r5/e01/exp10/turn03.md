```python
from itertools import accumulate
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.optimize import linprog
import sympy as sp

pts = [(i,j) for j in range(7) for i in range(7-j)]
idx = {p:k for k,p in enumerate(pts)}
inside = [idx[i,j] for i,j in pts if i*j and i+j<6]
rh = []
for i,j in pts:
    for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
        q=((i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d))
        if all(p in idx for p in q):
            rh.append(tuple(idx[p] for p in q))
A=np.zeros((28,45),dtype=int)
for k,(a,b,c,d) in enumerate(rh):
    A[[a,b],k]=1
    A[[c,d],k]=-1

# Express each necessary Horn bound as a nonnegative sum of actual rhombus slacks.
sides=[[(i,0) for i in range(7)],[(6-j,j) for j in range(7)],[(0,j) for j in range(7)]]
for I,J,K in [((1,2,3,5),(2,3,4,5),(2,3,4,6)),
              ((1,3,4,5),(2,3,4,5),(2,4,5,6)),
              ((1,2,3,4,5),(2,3,4,5,6),(2,3,4,5,6))]:
    y=np.zeros(28,dtype=int)
    for S,side,sgn in zip((I,J,K),sides,(1,1,-1)):
        for j in S:
            y[idx[side[j]]]+=sgn
            y[idx[side[j-1]]]-=sgn
    lp=linprog(np.ones(45),A_eq=A,b_eq=y,bounds=(0,None),method="highs")
    assert lp.success
    q=[Fraction(float(x)).limit_denominator(10000) for x in lp.x]
    assert min(q)>=0 and all(sum(int(A[i,j])*q[j] for j in range(45))==int(y[i]) for i in range(28))
    print("Horn bound",I,J,K,"certified by zero-based rhombi",[(j,str(x)) for j,x in enumerate(q) if x])

def parts(b,t,s,v,w):
    return ((2*t+b,2*t,t+b,t,b,0),
            (8*s+3*b+v+w,4*s+b,3*s,2*s,s,0),
            (2*t+4*s+2*b,2*t+4*s+b,t+3*s+b+v,t+3*s+b,2*s+b+w,2*s+b))

def hives(x):
    L,U,N=[list(accumulate(row,initial=0)) for row in parts(*x)]
    lo=[N[j]+L[i+j]-L[j] for i,j in pts]
    hi=[N[j]+L[i] for i,j in pts]
    for j in range(7):
        k=idx[6-j,j]
        y=L[6]+U[j]
        if not lo[k]<=y<=hi[k]:
            return []
        lo[k]=hi[k]=y
    out=[]
    def visit(l,h):
        while True:
            changed=False
            for a,b,c,d in rh:
                slack=h[a]+h[b]-l[c]-l[d]
                if slack<0:
                    return
                for k in (a,b):
                    if h[k]-slack>l[k]:
                        l[k]=h[k]-slack
                        changed=True
                for k in (c,d):
                    if l[k]+slack<h[k]:
                        h[k]=l[k]+slack
                        changed=True
            if not changed:
                break
        k=min((k for k in inside if l[k]<h[k]),key=lambda k:h[k]-l[k],default=None)
        if k is None:
            assert all(l[a]+l[b]>=l[c]+l[d] for a,b,c,d in rh)
            out.append(tuple(l[i] for i in inside))
            return
        for y in range(l[k],h[k]+1):
            ll,hh=l.copy(),h.copy()
            ll[k]=hh[k]=y
            visit(ll,hh)
    visit(lo,hi)
    return out

seeds=[(1,3,1,0,0),(1,3,1,0,1),(1,3,1,1,0),(1,4,1,0,3)]
dirs=[(0,1,0,i,j) for i in (0,1) for j in (0,1)]+[(0,2,1,0,0),(0,3,1,0,2)]
for k in seeds+dirs:
    H=hives(k)
    print("seed" if k[0] else "direction",k,"exact count",len(H),
          "witnesses",H[:4 if k[0] else 1])

# A constructive reduction to those seeds, in coordinates u=t-2s.
def decompose(t,s,v,w):
    u=t-2*s
    assert s>=1 and 0<=v<=u and 0<=w<=u+s and v+w<=2*u-1
    used=Counter()
    while s>1:
        if w==u+s:
            used[dirs[5]]+=1
            u-=1
            w-=2
        else:
            used[dirs[4]]+=1
        s-=1
    if w==u+1:
        seed=seeds[3]
    else:
        seed=seeds[2] if v==u else seeds[1] if w==u else seeds[0]
    _,t0,_,v0,w0=seed
    k=u-(t0-2)
    v-=v0
    w-=w0
    assert 0<=v<=k and 0<=w<=k
    used[seed]+=1
    for j in range(k):
        used[(0,1,0,int(j<v),int(j<w))]+=1
    return tuple(sum(n*r[i] for r,n in used.items()) for i in range(5))
total=0
for s in range(1,13):
    for u in range(1,23):
        for v in range(u+1):
            for w in range(min(s+u,2*u-1-v)+1):
                x=(1,u+2*s,s,v,w)
                assert decompose(*x[1:])==x
                total+=1
print("reconstructions checked",total)

# s=0: diagonal edge increments interlace mu=(3B+V+W,B,0,0,0,0),
# so increments numbered >=3 vanish on every diagonal i+j=k.
B,T,V,W=sp.symbols("B T V W")
L,U,N=[list(accumulate(row,initial=0)) for row in parts(B,T,0,V,W)]
X=sp.symbols("x2:7")
z=list(accumulate((0,0,*X)))  # z[1]=0, z[6]=x2+...+x6=B
h=[L[i] if j==0 else N[i+j]-z[i+j] if j==1 else N[i+j] for i,j in pts]
print("s=0: impose sum(x2,...,x6)=B; distinct nonzero rhombus slacks:")
for f in sorted({sp.expand(h[a]+h[b]-h[c]-h[d]) for a,b,c,d in rh},key=str):
    if f!=0:
        print(f)
```
