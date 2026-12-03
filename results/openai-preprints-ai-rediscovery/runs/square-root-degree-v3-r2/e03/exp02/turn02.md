```python
from itertools import product
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter

D = 64
N = D**7
# Each triple: counts of free positive literals, free negative literals,
# pinned ones, pinned zeros. Global complementation allows z free positive or 0.
T = [s for s in product(range(4), repeat=4) if sum(s)==3]
def unsigned(s):
    u,v,a,b=s
    return (u+v,a,b)

@lru_cache(None)
def deg(z,ts):
    n=z+sum(r for r,a,b in ts)
    A=[]
    for x in range(1<<n):
        w=x&z
        off=z
        counts=[]
        for r,a,b in ts:
            counts.append(a+((x>>off)&((1<<r)-1)).bit_count())
            off+=r
        A.append(w ^ any(counts[i]==3*(1-w) and 0<counts[(i+1)%3]<3 for i in range(3)))
    for i in range(n):
        for x in range(1<<n):
            if (x>>i)&1: A[x]-=A[x^(1<<i)]
    return max((x.bit_count() for x,c in enumerate(A) if c),default=0)

gates=[]
for z in (0,1):
    for ts in product(range(len(T)),repeat=3):
        if ts>ts[1:]+ts[:1] or ts>ts[2:]+ts[:2]: continue
        us=tuple(unsigned(T[t]) for t in ts)
        d=deg(z,us)
        assert d<=5
        gates.append((z,ts,d,z+sum(r for r,a,b in us)))
print("degree counts of representatives",sorted(Counter(g[2] for g in gates).items()))

def hull(points,x):
    H=[]
    for q,(l,g) in sorted(points.items()):
        while len(H)>=2:
            a,b,_=H[-2]; c,e,_=H[-1]
            if (e-b)*(q-c)>(l-e)*(c-a): break
            H.pop()
        H.append((q,l,g))
    for (a,b,g),(c,e,h) in zip(H,H[1:]):
        if a<=x<=c: return F(b*(c-x)+e*(x-a),(c-a)*N),(g,h)

best={}; tangent={}; bad=Counter()
for p in range(1,33):
    t=D-p
    tab=[]
    for u,v,one,zero in T:
        a=0 if zero else p**u*t**v*D**one
        b=0 if one else t**u*p**v*D**zero
        tab.append((a,b,D**3-a-b,[(k,a//y,-b//(D-y)) for k,y in ((u,p),(v,t)) if k]))
    rows=[{} for _ in range(6)]
    for z,ts,d,n in gates:
        w=z*p
        B=[tab[i] for i in ts]
        K=[(D-w)*a-w*b for a,b,_,_ in B]
        q=w*D**6+sum(K[i]*B[(i+1)%3][2] for i in range(3))
        v=z*abs(D**6-sum((a+b)*B[(i+1)%3][2] for i,(a,b,_,_) in enumerate(B)))
        for i,(_,_,_,dl) in enumerate(B):
            for k,da,db in dl:
                v+=k*abs(((D-w)*da-w*db)*B[(i+1)%3][2]-K[i-1]*(da+db))
        l=v*D
        assert 0<=q<=N
        for e,Q in enumerate((q,N-q)):
            g=(z,ts,e)
            if Q not in rows[d] or rows[d][Q][0]<l: rows[d][Q]=(l,g)
        if n>d and d:
            R=F(2*p*t*l,D*(p*N+(D-2*p)*min(q,N-q)))
            if d not in tangent or R>tangent[d][0]: tangent[d]=(R,p,z,ts)
            if R**2>d: bad[d]+=1
    pts=rows[0].copy()
    for d in range(1,6):
        for q,(l,g) in rows[d].items():
            if q not in pts or pts[q][0]<l: pts[q]=(l,g)
        gain,pair=hull(pts,p*N//D)
        if d not in best or gain>best[d][0]: best[d]=(gain,p,pair)
        if gain**2>d: print("WIN",p,d,gain,pair)
print("max hull gain, bias numerator, witnesses",best)
print("tangent worst ratios (n>d)",tangent)
print("tangent failures",bad)
```
