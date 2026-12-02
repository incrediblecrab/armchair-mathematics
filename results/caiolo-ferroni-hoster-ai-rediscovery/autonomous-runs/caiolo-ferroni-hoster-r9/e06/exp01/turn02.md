```python
from pathlib import Path
import sys, time
work = Path("wvaf_ljtfslef").resolve()
assert (work / "wvaf.py").is_file()
sys.path.insert(0, str(work))
import wvaf as z

batch_src = r'''
import json, time
from pathlib import Path
from math import comb
import numpy as np
import wvaf as z

def direct(r, m):
    # Rank by the defining minimum, taking min over one membership bit at a time.
    shape = (4,)*8
    rank = np.array([r[sum(((p>>(7-h))&1)<<h for h in range(8))]
                     for p in range(256)], dtype=np.int32).reshape((2,)*8)
    for h, size in enumerate(m):
        u,v = np.moveaxis(rank,h,0)
        rank = np.stack([np.minimum(u+b,v) for b in (0,1,2,size)],axis=h)
    flat = np.ones(shape,dtype=bool)
    for h in range(8):
        f = np.moveaxis(flat,h,0)
        a = np.moveaxis(rank,h,0)
        f[:3] &= a[:3] < a[1:]
    R=r[-1]
    ix=[np.flatnonzero((flat & (rank==i)).ravel()) for i in range(R+1)]
    H=np.zeros((4**8,R+1),dtype=object)
    for i,inds in enumerate(ix):
        H[inds,R-i]=(-1)**(R-i)
    # QH=Z, top column. The upper zeta sum counts actual containing flats.
    for j in range(R,0,-1):
        width=max(1,R-j+1)
        u=np.zeros((4**8,width),dtype=object)
        u[ix[j]]=H[ix[j],:width]
        U=u.reshape(shape+(width,))
        for h,size in enumerate(m):
            v=np.moveaxis(U,h,0)
            v[0]+=size*v[1]+comb(size,2)*v[2]+v[3]
            v[1]+=(size-1)*v[2]+v[3]
            v[2]+=v[3]
        for i in range(j):
            d=j-i
            vals=u[ix[i]]*((-1)**(d+1))
            for shift in range(d+1):
                H[ix[i],shift:shift+width]+=vals
    ans=H[0].tolist()
    assert ans[-1]==0 and ans[:-1]==ans[-2::-1]
    return ans[:-1], list(map(len,ix))

def actual(p,m):
    wt=np.array([1],dtype=object)
    for size in m:
        wt=np.outer(wt,[comb(size-3,k) for k in range(3)]).ravel()
    return (wt@p).tolist()

def to_H(g):
    return [sum(c*comb(11-2*k,j-k) for k,c in enumerate(g) if 0<=j-k<=11-2*k)
            for j in range(12)]

def direct_checks():
    vk,vp,fk,fp,reps,_=z.orbits()
    w={a for a in z.quart if z.W[a]<4}
    def overlaps(ij):
        i,j,_=ij
        v,f=set(vk[i]),set(fk[j])
        return (len(w&v&f),len(w&v)+len(w&f)+len(v&f))
    hi=max(reps,key=overlaps)
    lo=min(reps,key=overlaps)
    i,j,_=hi
    a=min(w & set(vk[i]) & set(fk[j]))
    cases=[(hi,(3,)*8),(hi,tuple(5+h if a>>h&1 else 3 for h in range(8))),
           (lo,(3,4,5,6,7,8,9,10))]
    for (i,j,_),m in cases:
        r=z.rho(i,j)
        H,counts=direct(r,m)
        g=actual(z.expansion(r),m)
        assert to_H(g)==H,(i,j,m,g,H)
        print("QH=Z match",i,j,"overlap",overlaps((i,j,0)),"sizes",m,
              "gamma",g,"D",(np.array(g,dtype=object)@z.D).tolist(),flush=True)
        if m==(3,)*8: print("H ascending",H,"flat orbit counts",counts,flush=True)

def batch(start,cap,seconds=210):
    reps=z.orbits()[4]
    begin=time.monotonic()
    stats=dict(start=start,end=start,nonzero=0,orbit_weight=0,
               minD=None,minBase=None,maxBase=None,fail=[])
    for it in range(start,min(len(reps),start+cap)):
        i,j,o=reps[it]
        p=z.expansion(z.rho(i,j))
        d=p@z.D
        nz=np.any(p!=0,axis=1)
        low=list(map(int,d[nz].min(axis=0)))
        base=list(map(int,d[0]))
        if min(low)<0 or min(base)<=0:
            stats["fail"].append([it,i,j,base,low])
        for key,row,op in [('minD',low,min),('minBase',base,min),('maxBase',base,max)]:
            old=stats[key]
            stats[key]=row if old is None else list(map(op,row,old))
        stats['nonzero']+=int(nz.sum())
        stats['orbit_weight']+=o
        stats['end']=it+1
        if time.monotonic()-begin>seconds: break
    dest=Path(__file__).parent/('summary_%04d.json'%start)
    dest.write_text(json.dumps(stats))
    print("batch",stats["start"],stats["end"],"seconds",round(time.monotonic()-begin,2),
          "rows",stats["nonzero"],"min D",stats["minD"],"min base",stats["minBase"],
          "failures",len(stats["fail"]),stats["fail"][:2],flush=True)
    return stats
'''
(work / "wvaf_batch.py").write_text(batch_src)
import wvaf_batch as b
b.direct_checks()
b.batch(0,2460,195)
```
