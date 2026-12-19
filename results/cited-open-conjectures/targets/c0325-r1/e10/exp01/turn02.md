```python
from pathlib import Path
import pickle, sys
work=Path("/home/runner/work/_temp/w/weighted_bmy_jnlwq5w2")
sys.path.insert(0,str(work))
src=r'''
from math import gcd
from functools import reduce
from itertools import combinations
import numpy as np

def dot(x,y): return sum(i*j for i,j in zip(x,y))
def prim(v):
    d=reduce(gcd,v)
    return tuple(i//d for i in v)
def clip(poly,h):
    out=[]
    for u,v in zip(poly,poly[1:]+poly[:1]):
        d,e=dot(h,u),dot(h,v)
        if d>=0: out.append(u)
        if d*e<0:
            s=1 if d>0 else -1
            out.append(prim(tuple(s*(d*j-e*i) for i,j in zip(u,v))))
    return out

def data(a,b,P,Q,S):
    types=[(0,1,1)]
    for n,flip in [(a,False),(b,True)]:
        for k in range(1,n+1):
            types.append((1,0,k) if flip else (1,k,0))
            if k>=2: types.append((0,1,k) if flip else (0,k,1))
    idx={t:i for i,t in enumerate(types)}
    def hist(profs,flip):
        arr=np.zeros((len(profs),len(types)),dtype=np.int64)
        for i,(p,off) in enumerate(profs):
            for k in p: arr[i,idx[(1,0,k) if flip else (1,k,0)]]+=1
            for k in off: arr[i,idx[(0,1,k) if flip else (0,k,1)]]+=1
            arr[i,0]=-sum(off)
        return arr
    H=hist(P,False)[S[:,0]]+hist(Q,True)[S[:,1]]
    H[:,0]+=a*b
    assert (H>=0).all()
    active=H.any(axis=0)
    return [t for t,ok in zip(types,active) if ok],np.ascontiguousarray(H[:,active])

def layout(a,b,types):
    T=(1,a,b)
    poly=[(1,0,0),(0,1,0),(0,0,1)]
    for l in range(3):
        poly=clip(poly,tuple(T[i]-3*(i==l) for i in range(3)))
    adm=[tuple(2*t-3*x for t,x in zip(T,z)) for z in types]
    # At a (k,1) crossing, only its singleton can dominate if k>=2.
    dom=[tuple(2*(i==z.index(1))-z[i] for i in range(3)) if max(z)>=2
         else (0,0,0) for z in types]
    cells=[poly]; seen=set()
    for h in dom+adm:
        if not any(h): continue
        h=prim(h)
        key=min(h,tuple(-i for i in h))
        if key in seen: continue
        seen.add(key)
        new=[]
        for c in cells:
            vals=[dot(u,h) for u in c]
            if min(vals)<0<max(vals):
                new.extend([clip(c,h),clip(c,tuple(-i for i in h))])
            else: new.append(c)
        cells=new
    prepared=[]
    for c in cells:
        middle=tuple(map(sum,zip(*c)))
        invalid=tuple(i for i,h in enumerate(adm) if dot(middle,h)<0)
        dominating=tuple(dot(middle,h)>0 for h in dom)
        prepared.append((tuple(c),invalid,dominating))
    return prepared,dom

def matrix(types,dom,dominating):
    pairs=((0,0),(1,1),(2,2),(0,1),(0,2),(1,2))
    arr=[]
    for t,h,on in zip(types,dom,dominating):
        if sum(t)==2:
            arr.append([2*t[i]*t[j] if i!=j else 0 for i,j in pairs])
        else:
            arr.append([t[i]*t[j]-(h[i]*h[j] if on else 0) for i,j in pairs])
    return np.array(arr,dtype=np.int64)

def cross(u,v):
    return (u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
def prodcoef(u,v):
    return np.array([u[0]*v[0],u[1]*v[1],u[2]*v[2],
        u[0]*v[1]+u[1]*v[0],u[0]*v[2]+u[2]*v[0],u[1]*v[2]+u[2]*v[1]],
        dtype=np.int64)
'''
(work/"bmy.py").write_text(src)
from bmy import data,layout
for a in (8,9):
    with (work/f"s{a}.pkl").open("rb") as f: a,b,P,Q,S=pickle.load(f)
    types,H=data(a,b,P,Q,S)
    cells,dom=layout(a,b,types)
    from collections import Counter
    patterns=Counter(c[1] for c in cells)
    fits={k:(~H[:,list(k)].any(axis=1)).sum() if k else len(H) for k in patterns}
    print((a,b),"types",len(types),"cells",len(cells),"distinct quadratics' signatures",
          len(set(c[2] for c in cells)),"feasible cell/profile pairs",
          sum(fits[k]*v for k,v in patterns.items()),"max ray coordinate",
          max(max(u) for c,_,_ in cells for u in c),flush=True)
```
