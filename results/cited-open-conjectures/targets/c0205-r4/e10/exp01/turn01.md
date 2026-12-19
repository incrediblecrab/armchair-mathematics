```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="path5515-"))
src = r'''
import itertools as it
import numpy as np
from collections import Counter

V = tuple(range(15))
P, Q, z = tuple(range(7)), tuple(range(7,14)), 14
H = ((7,0),(z,0),(z,1),(8,1),
     (9,2),(9,z),(10,z),(10,3),
     (11,4),(12,4),(12,5),(13,5),(13,6))
E = tuple((u,v) for u in V for v in V if u != v and
          (u in P or v in Q))
def mask(vs): return sum(1 << v for v in vs)
ALL, PM, QM = (1<<15)-1, mask(P), mask(Q)
B = np.arange(1<<15,dtype=np.int32)
pc = np.array([i.bit_count() for i in range(1<<15)],dtype=np.int16)
od = [3 if u in P else 4 for u in V]
idg = [3 if v in Q else 4 for v in V]
ro = [od[u]-sum(a==u for a,b in H) for u in V]
ci = [idg[v]-sum(b==v for a,b in H) for v in V]
assert sum(od)==sum(idg)==53 and sum(ro)==sum(ci)==40
def domains():
    xs=[[] for _ in H]; ys=[[] for _ in H]
    allcuts=sole=0
    for a,b in it.combinations(V,2):
        s=(1<<a)|(1<<b)
        x=B[(B&s)==0][1:-1]
        y=ALL^s^x
        allcuts+=len(x)
        crossing=np.zeros(len(x),dtype=np.int32)
        for i,(u,v) in enumerate(H):
            crossing |= (((x>>u)&(y>>v)&1)<<i)
        good=(crossing!=0)&((crossing&(crossing-1))==0)
        sole+=int(good.sum())
        x,y,crossing=x[good],y[good],crossing[good]
        ok=np.ones(len(x),dtype=bool)
        for u in Q+(z,):
            cap=pc[(ALL^y)&QM&~(1<<u)]
            ok &= ((x&(1<<u))==0)|(cap>=ro[u])
        for v in P+(z,):
            cap=pc[(ALL^x)&PM&~(1<<v)]
            ok &= ((y&(1<<v))==0)|(cap>=ci[v])
        # Each P can use at most one light arc, and at most two P need one.
        for t,other,L,R in ((x,y,PM,QM),(y,x,QM,PM)):
            need=np.zeros(len(x),dtype=np.int16)
            for u in V:
                if not L&(1<<u): continue
                cap=pc[(ALL^other)&(L|(1<<z))&~(1<<u)]
                inside=(t&(1<<u))!=0
                ok &= ~inside | (cap>=3) | ((cap==2)&(((ALL^other)&R)!=0))
                need += inside & (cap<3)
            ok &= need<=2
        for i in range(len(H)):
            keep=ok&(crossing==1<<i)
            xs[i].extend(x[keep].tolist()); ys[i].extend(y[keep].tolist())
    return [(np.array(x,dtype=np.int32), np.array(y,dtype=np.int32))
            for x,y in zip(xs,ys)], allcuts, sole

def size_prune(D):
    # At a common head, disjoint X shores exclude all its nonheavy
    # predecessors and the head. Use the dual bound at a common tail.
    D=[(x.copy(),y.copy()) for x,y in D]
    while all(len(x) for x,y in D):
        changed=False
        for i,(u,v) in enumerate(H):
            x,y=D[i]; ok=np.ones(len(x),dtype=bool)
            for j,(a,b) in enumerate(H):
                if i==j: continue
                xx,yy=D[j]
                if not len(xx): return D
                if b==v: ok &= pc[x]+pc[xx].min()<=14-ci[v]
                if a==u: ok &= pc[y]+pc[yy].min()<=14-ro[u]
            if not ok.all(): D[i]=(x[ok],y[ok]); changed=True
        if not changed: break
    return D
'''
(work/"setup.py").write_text(src)
exec(src)
d,total,sole=domains()
D=size_prune(d)
np.savez_compressed(work/"cuts.npz",**{f"{c}{i}":a for i,pair in enumerate(D)
                                        for c,a in zip("xy",pair)})
print("work",work,"ordered cuts",total,"sole heavy crossing",sole)
print("arc : local count -> size-pruned count; X-size histogram")
for e,(x0,_),(x,y) in zip(H,d,D):
    print(e,len(x0),"->",len(x),dict(sorted(Counter(pc[x].tolist()).items())))
```
