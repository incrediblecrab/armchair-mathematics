```python
import sys, pathlib, time
sys.path.insert(0, "/tmp/fourcol_2hsph6vf")
from tube4 import *
work = pathlib.Path("/tmp/fourcol_2hsph6vf")
extra = r'''
from tube4 import *

def variant(H,seed,off,kind,orientation=0,density=.5):
    B,E=tube(H,seed,off,(0,orientation),density)
    if "double" in kind:
        assert H%2==0
        m=H//2
        half=[e for e in E if max(e[:2])//4<=m]
        def rot(v):return 4*(H-v//4)+(v%4+1)%4
        D={tuple(sorted((u,v))):(a,b) for u,v,a,b in half}
        for u,v,a,b in half:
            key=tuple(sorted((rot(u),rot(v))))
            assert key not in D or D[key]==(a,b)
            D[key]=(a,b)
        E=[(u,v,a,b) for (u,v),(a,b) in D.items()]
    if "cube" in kind:
        mid=(H-1)//2
        E=[e for e in E if not (e[0]//4==mid and e[1]//4==mid+1 and e[0]%4!=e[1]%4)]
    if "hub" in kind:
        for i in (0,H):
            ring=list(range(4*i,4*i+4))
            E=[e for e in E if not (e[0] in ring and e[1] in ring and (e[0]-e[1])%4==2)]
            hub=4*(H+1)+(i!=0)
            bag=ring+[hub]
            if i:B.append(bag)
            else:B.insert(0,bag)
            for j,u in enumerate(ring):
                E.append((u,hub,1,0) if (j+(i!=0)*orientation)%2==0 else (u,hub,2,off))
    return B,E
'''
(work/"variants.py").write_text(extra)
from variants import variant
cases=[(9,s,o,"plain",r,.5) for o in (0,-1,1) for s,r in ((19,0),(41,1))]
cases += [(H,s,o,t,r,p) for H,s,o,t,r,p in [
    (9,3,0,"cube",1,.2),(9,11,-1,"cube",0,.8),
    (9,23,1,"hub",0,.4),(9,37,0,"cube-hub",1,.7),
    (8,43,-1,"double",1,.6),(8,47,0,"double-hub",1,.25),
    (8,53,1,"double-cube",0,.3),(8,59,0,"double-cube-hub",1,.75)]]
t0=time.monotonic()
for H,seed,off,kind,ori,p in cases:
    B,E=variant(H,seed,off,kind,ori,p)
    base=girths([(u,v,0,a) for u,v,a,b in E],0)[0]
    g,h=girths(E,2)
    if h<9:
        print("ineligible at d=2",kind,seed,off,g,h,flush=True)
        continue
    # q=1/d. At even d the parity of ad+b is fixed. With palette
    # (4d-1)/d and membership (2d-1)/d, all constraints are affine in q.
    ends=[]
    for sign in (+1,-1):
        out=solve(B,E,2,mode="projection",sign=sign)
        ends.append(sign*out[0] if isinstance(out[0],F) and out[0]==out[1] else str(out))
    print(kind,seed,off,"base-girth,g2,h2",base,g,h,"exact q projection",ends,flush=True)
    if isinstance(ends[1],F) and ends[1]<F(1,2):
        print("EXCLUDED d=2; edge vector",E,flush=True)
    if time.monotonic()-t0>215:break
```

