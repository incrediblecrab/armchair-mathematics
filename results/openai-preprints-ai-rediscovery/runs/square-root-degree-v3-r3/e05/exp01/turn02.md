```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import defaultdict
from math import comb, prod
from fractions import Fraction as F
import numpy as np

# Enumerate all Boolean Newton polynomials of total degree <=d on a
# product of weight intervals. A new slice has its high coefficients
# forced by the slices already chosen.
@lru_cache(None)
def basis(shape,d):
    return tuple(a for a in product(*(range(min(d,t)+1) for t in shape)) if sum(a)<=d)

@lru_cache(None)
def polys(shape,d):
    if not shape:
        return [(0,), (1,)]
    t,sh=shape[-1],shape[:-1]
    aa=basis(sh,d)
    old=polys(sh,d)
    top=[tuple(i for i,a in enumerate(aa) if sum(a)+j>d) for j in range(t+1)]
    idx=[defaultdict(list) for _ in range(t+1)]
    for j in range(1,t+1):
        for v in old:
            idx[j][tuple(v[i] for i in top[j])].append(v)
    out=[]
    lookup=[(aa.index(a[:-1]),a[-1]) for a in basis(shape,d)]
    def walk(delta):
        j=len(delta)
        if j>t:
            out.append(tuple(delta[k][i] for i,k in lookup))
            return
        pred=tuple(sum(comb(j,k)*delta[k][i] for k in range(j)) for i in range(len(aa)))
        for v in idx[j].get(tuple(pred[i] for i in top[j]),()):
            walk(delta+[tuple(x-y for x,y in zip(v,pred))])
    for v in old:
        walk([v])
    return out

def hull(points):
    best={}
    for x,y,t in points:
        if x not in best or y>best[x][0]:
            best[x]=y,t
    h=[]
    for x,(y,t) in sorted(best.items()):
        while len(h)>1:
            a,b,_=h[-2]; c,e,_=h[-1]
            if (e-b)*(x-c)>(y-e)*(c-a):
                break
            h.pop()
        h.append((x,y,t))
    return h

def weights(shape,ori,aa,a,b,d):
    def elem(t,s,k):
        if k<0 or k>t: return 0
        return sum(comb(s,j)*comb(t-s,k-j)*(b-a)**j*a**(k-j)
                   for j in range(max(0,k-t+s),min(k,s)+1))
    v=[[elem(t,s,k) for k in range(min(t,d)+1)] for t,s in zip(shape,ori)]
    w=[[prod(v[i][k] for i,k in enumerate(r))*b**(d-sum(r)) for r in aa]]
    multiplicities=[]
    for i,(t,s) in enumerate(zip(shape,ori)):
        for f,num in ((0,t-s),(1,s)):
            if not num: continue
            multiplicities.append(num)
            w.append([prod(v[j][k] for j,k in enumerate(r) if j!=i)*
                      elem(t-1,s-f,r[i]-1)*b**(d-sum(r)) for r in aa])
    return np.array(w,np.int64).T,np.array(multiplicities,np.int64)

def batch_hull(X,Y,tag):
    perm=np.lexsort((-Y,X))
    keep=perm[np.r_[True,X[perm[1:]]!=X[perm[:-1]]]]
    return hull((int(X[k]),int(Y[k]),tag+(int(k),)) for k in keep)

dyads=[(a,16) for a in range(1,9)]+[(1,32)]
def scan(d,shapes):
    hs={ab:[] for ab in dyads}
    counts=[]
    for sh in shapes:
        vs=polys(sh,d)
        aa=basis(sh,d)
        pts=np.array(vs,np.int64)
        # Discard gates ignoring a whole group; their true shape is scanned separately.
        active=np.ones(len(pts),bool)
        for i in range(len(sh)):
            active &= np.any(pts[:,[j for j,r in enumerate(aa) if r[i]]]!=0,axis=1)
        pts=pts[active]
        counts.append((sh,len(vs),len(pts)))
        if not len(pts): continue
        for ori in product(*(range(t+1) for t in sh)):
            if any(sh[i]==sh[i+1] and ori[i]>ori[i+1] for i in range(len(sh)-1)): continue
            for a,b in dyads:
                w,nums=weights(sh,ori,aa,a,b,d)
                z=pts@w
                hh=batch_hull(z[:,0],np.abs(z[:,1:])@nums,(sh,ori))
                hs[a,b]=hull(hs[a,b]+hh)
    print("counts (shape, all, all groups active):",counts,flush=True)
    scores=[]
    for a,b in dyads:
        U=b**d
        h=hull(hs[a,b]+[(0,0,'zero'),(U,0,'one')])
        for (x,y,t),(u,v,s) in zip(h,h[1:]):
            if x<=a*U//b<=u:
                lam=F(a*U//b-x,u-x)
                scores.append(((y+lam*(v-y))/b**(d-1),F(a,b),t,s,lam))
                break
    print("d",d,"best",max(scores,key=lambda v:v[0]),"all gains",
          [(str(p),round(float(g),5)) for g,p,*_ in scores],flush=True)

scan(3,[sh for l in (1,2,3) for sh in combinations_with_replacement(range(1,5),l)
        if sum(sh)<=10]+[(1,1,1,2),(1,1,1,3),(1,1,2,2),(1,1,2,3),
                         (1,2,2,2),(1,2,2,3),(2,2,2,2)])
```

