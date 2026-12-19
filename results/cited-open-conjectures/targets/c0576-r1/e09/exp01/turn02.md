```python
from pathlib import Path
import sys
if "root" not in globals():
    (root,) = [p.resolve() for p in Path(".").glob("vamos13_*") if (p/"core.py").is_file()]
sys.path.insert(0,str(root))
from core import *
src = r'''
from core import *
from functools import reduce
from operator import and_
def exterior(T):
    # For m=11 the exterior budget is 2. Record exactly those exterior
    # lines of height 2; don't assume that the other lines have height 0.
    I=ins(T)
    out=[p for p in points if not T&p]
    pure=[L for L in lines if not T&L]
    crosses=[[0]+[p|q for q in out] for p in points if p&T]
    pureopts={()}
    for q in out:
        star=[L for L in pure if q&L]
        for j in range(1,len(star)+1): pureopts.update(combinations(star,j))
    # A height-2 exterior line in H forces c_H=h(T&H)+2.
    # This follows by packing T,H on [T&H,E] for the upper bound,
    # and packing the line with T&H on their intersection in H for
    # the lower bound (when T&H is a point, just use c_H>=2).
    def ok(B):
        groups={}
        for S in B:
            U=T&S
            groups[U]=groups.get(U,255)&(S&~T)
        for H in planes:
            if H!=T and any(sub(J,H) for J in B):
                U=T&H
                groups[U]=groups.get(U,255)&(H&~T)
        return all(groups.values())
    stab=[p for p in auts if mapmask(T,p)==T]
    maps=[{L:mapmask(L,p) for L in lines} for p in stab]
    visited=set(); result=[]
    for A in product(*crosses):
        cross=tuple(x for x in A if x)
        for B0 in pureopts:
            B=tuple(sorted(B0+cross))
            if B in visited: continue
            orbit={tuple(sorted(f[L] for L in B)) for f in maps}
            visited.update(orbit)
            if ok(B): result.append((min(orbit),len(orbit)))
    return sorted(result)
def internal(T,m):
    import numpy as np
    I=ins(T); inside=[p for p in points if p&T]
    partial=[((),(0,)*len(inside))]
    for j,L in enumerate(I):
        new=[]
        ends=[i for i,p in enumerate(inside) if p&L]
        for b,sums in partial:
            ub=min([m-sums[i] for i in ends]+[m-b[k] for k,K in enumerate(I[:j]) if not K&L])
            for v in range(ub+1):
                y=list(sums)
                for i in ends:y[i]+=v
                new.append((b+(v,),tuple(y)))
        partial=new
    # Point-star bounds also imply all three-edge half-triangle cuts.
    return np.array([b for b,_ in partial],dtype=np.int32)
'''
(root/"s2.py").write_text(src)
from s2 import *
import numpy as np
for T in reps:
    I=ins(T); x=internal(T,11); opts=exterior(T)
    # Exact lower bound for P. A group through internal line i contributes
    # -C2(b_i)-b_i * #{g=2}; at most one g=2, impossible if b_i>9.
    # Every marked exterior J contributes -10 + sum_{L coplanar with J} b_L.
    # No unmarked exterior line changes P; planes with no internal line
    # have height <=2.
    base=55-(x*(x-1)//2+x*(x<=9)).sum(axis=1)
    cop={J:np.array([any(sub(J|L,H) for H in planes) for L in I],dtype=np.int32)
         for J in lines if not sub(J,T)}
    cnt=left=0; worst=1000; hist={}
    for B,mult in opts:
        d=sum((cop[J] for J in B),start=np.zeros(len(I),dtype=np.int32))
        allow=np.all((x<=9)|(d==0),axis=1)
        low=base-10*len(B)+x@d
        n=int(np.sum(allow&(low<0)))
        cnt+=int(allow.sum()); left+=n
        worst=min(worst,int(np.min(low[allow])))
        h=hist.setdefault(len(B),[0,0]); h[0]+=1; h[1]+=n
    print(name(T),"int profiles",len(x),"ext marked patterns",sum(v for b,v in opts),
          "orbits",len(opts),"tested reduced pairs",cnt,"negative-P-bound pairs",left,
          "min bound",worst,"by N [orbits,pairs left]",hist,flush=True)
```
