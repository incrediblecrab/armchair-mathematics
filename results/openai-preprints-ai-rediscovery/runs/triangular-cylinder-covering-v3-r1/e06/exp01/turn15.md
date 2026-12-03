```python
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
import numpy as np

# Simultaneously bound every sub-menu, including menus whose profitable
# slices are too far apart for a single ball-window certificate.
# All affine endpoints are (intercept, slope)/96.
K = 96
S = 10**10
def interval(c,p,w):
    v = [K*(c-w/2), K*p, K*(c+w/2)]
    assert all(x == int(x) for x in v)
    return ((int(v[0]),int(v[1])),(int(v[2]),int(v[1])))
def body(side):
    return ((-48,-48*side),(48,48*side))
def ts_events(groups):
    T = {F(-1),F(0),F(1)}
    for seq in groups:
        for (c,p),(d,q) in combinations([e for I in seq for e in I],2):
            if p != q:
                t = F(d-c,p-q)
                if -1<t<1: T.add(t)
    return sorted(T)
def flo(x):
    return x.numerator//x.denominator
def ceil(x):
    return -flo(-x)

def bound(B,G):
    J = len(G)//2
    n = 2*J
    N = 1<<n
    hx = [interval(c,p,w) for c,p,w in G]
    vy = [interval(c,q,h) for c,q,h in B]
    T = ts_events([[body(1)]+hx,[body(-1)]+vy])
    masks = np.arange(N,dtype=np.int64)
    L = (1<<J)-1
    price = np.zeros(N,dtype=np.int64)
    for i,(_,p,w) in enumerate(G):
        _,q,h=B[i//J]
        rad=(w*h)**2/(F(1,2)+p*p+q*q)
        pc=isqrt(flo(S*S*rad))
        price += pc*((masks>>i)&1)
    D=np.zeros(N,dtype=np.int64)
    early=np.ones(N,dtype=np.int64)*S
    late=-early
    for j,t in enumerate(T):
        a,b=t.as_integer_ratio()
        def evalI(I):
            return tuple(c*b+p*a for c,p in I)
        xl,xr=evalI(body(1)); yl,yr=evalI(body(-1))
        m=max(xr-xl,yr-yl)
        xs=[(max(x,xl),min(y,xr)) for x,y in map(evalI,hx)]
        ys=[(max(x,yl),min(y,yr)) for x,y in map(evalI,vy)]
        h1,h2=[max(0,y-x) for x,y in ys]
        h12=max(0,min(y for x,y in ys)-max(x for x,y in ys))
        hU=h1+h2-h12
        events=sorted({x for I in xs if I[0]<I[1] for x in I})
        # z[mask] = length of union selected by mask, in units 1/(K*b).
        z=np.zeros(N,dtype=np.int64)
        for x,y in zip(events,events[1:]):
            cover=sum(1<<i for i,(l,r) in enumerate(xs) if l<=x and y<=r)
            z+=(y-x)*((masks&cover)!=0)
        z1=z[masks&L]; z2=z[masks&~L]
        f=np.maximum.reduce([np.zeros(N,dtype=np.int64),z1+h1-m,z2+h2-m,
                              z+h12-m,z1+z2-z+hU-m])
        dt=(T[min(j+1,len(T)-1)]-T[max(j-1,0)])/2
        # The maximum of affine functions is below its endpoint chord.
        D+=ceil(S*dt/(K*b))*f
        # Outward-round the saving, but inward-round witnessed spans.
        early=np.where(f>0,np.minimum(early,ceil(S*t)),early)
        late=np.where(f>0,np.maximum(late,flo(S*t)),late)
    ok=((masks&L)!=0)&((masks&~L)!=0)
    # Strictly more than one selected velocity in at least one band.
    multi=np.array([any(len({G[k][1] for k in range(i,i+J) if m>>k&1})>1
                        for i in [0,J]) for m in range(N)])
    ok &= multi
    remote = ok & ((late-early)*3>4*S)
    def best(f):
        ids=np.flatnonzero(f)
        if not len(ids): return (F(0),0)
        # Integer cross multiplication; no floating-point comparison.
        i=max(map(int,ids),key=lambda i:F(int(D[i]),int(price[i])))
        return F(int(D[i]),int(price[i])),i
    return int(ok.sum()),int(remote.sum()),best(ok),best(remote)

# At t=-3/4 the two row bands can tile the tall aperture; at +3/4
# they can coincide. Give each band four independently selectable strips:
# two for the early short columns, two for the late long columns.
out=[(F(0),None),(F(0),None)]
counts=[0,0]
nmenus=0
for h,q,phase,fast,split,mode in product(
        [F(7,8),F(1),F(3,4)], [F(7,24),F(1,2),F(1)],
        [F(-1,16),F(1,16)], [F(1),F(3)], [F(1,4),F(1,2)], range(2)):
    B=[(-h/2+F(3,4)*q+phase,q,h),(h/2-F(3,4)*q-phase,-q,h)]
    G=[]
    for j in range(2):
        s=1-2*j
        for sign in (-1,1):
            p=sign*fast
            G.append((F(3,4)*p+sign*split/2,p,split))
        for sign in (-1,1):
            p=(sign if mode else s)*fast
            target=s*F(7,16)+sign*F(7,32)
            G.append((target-F(3,4)*p,p,F(7,16)))
    a,b,u,v=bound(B,G)
    counts[0]+=a; counts[1]+=b; nmenus+=1
    for k,(ratio,mask) in enumerate([u,v]):
        if ratio>out[k][0]:
            out[k]=(ratio,(h,q,phase,fast,split,mode,mask))
print("menus, eligible selections, witnessed nonlocal selections:",nmenus,*counts)
for ratio,data in out:
    print("rational upper bound:",ratio,"<=",F(ceil(10**6*ratio),10**6),
          "at (height, speed, phase, fast, split, mode, mask):",data)
```
