```python
from pathlib import Path
import sys, pickle
ws = Path("/home/runner/work/_temp/w/nodal35_sp4ee7dg")
sys.path.insert(0,str(ws))
import prune
from collections import Counter
with (ws/"screen.pkl").open("rb") as f: data=pickle.load(f)

src=r'''
import prune
from functools import lru_cache
from itertools import product
from prune import A

@lru_cache(None)
def stripped(d,b,t):
    # Hub 0, path 0,...,d, b-t other neighbors of 0; t remaining
    # off-path vertices in parent-before-child order, none adjacent to 0.
    m=1+d+b-t
    base=list(range(d))+[0]*(b-t)
    targets=list(range(1,1+d+min(t,b-t)))
    out=set()
    for ps in product(*(targets+list(range(m,m+i)) for i in range(t))):
        kids=[[] for _ in range(m+t)]
        for i,p in enumerate((*base,*ps),1): kids[p].append(i)
        codes=[None]*len(kids)
        for i in reversed(range(len(kids))):
            codes[i]=tuple(sorted(codes[j] for j in kids[i]))
        out.add(codes[0])
    return tuple(out)

@lru_cache(maxsize=240000)
def pivot(T,x):
    # Positive pivot numerator and denominator for xI-A*A_T.
    # Return (0,1) if the subtree is not positive definite.
    num,den=x,1
    for ch in T:
        u,v=pivot(ch,x)
        if not u: return 0,1
        num,den=num*u-A*A*den*v,den*u
        if num<=0: return 0,1
    return num,den

@lru_cache(None)
def stripped_upper(d,b,t):
    trees=stripped(d,b,t)
    if not trees: return 0
    lo,hi=2*A,7*A
    while hi-lo>1:
        x=(lo+hi)//2
        if all(pivot(T,x)[0] for T in trees): hi=x
        else: lo=x
    return hi

old=prune.bucket
@lru_cache(None)
def improve(h,d,s):
    lb,ub=old(h,d,s)
    b=h-d-1
    # The chosen hub is a maximum in the ORIGINAL limb.
    ub=min(ub,(b-s+int(d>0))*A)
    for t in range(1,min(2,s)+1):
        ub=min(ub,stripped_upper(d,b,t))
    return lb,ub

def rescreen(n,U,allowed):
    src=open(prune.__file__).read().split("def screen(n,U):",1)[1]
    src=src.replace("lb,ub=bucket(h,d,s)",
                    "if (h,d,s) not in allowed: continue\n                lb,ub=improve(h,d,s)\n                if ub<=2*A: continue")
    ns=dict(vars(prune),allowed=allowed,improve=improve)
    exec("def run(n,U):"+src,ns)
    return ns["run"](n,U)
'''
(ws/"refine.py").write_text(src)
import refine
refined={}
for n,(gs,pairs) in data.items():
    allowed={v for p in pairs for v in p}
    pp=refine.rescreen(n,gs[7][1],allowed)
    assert set(pp)<=set(pairs)
    refined[n]=pp
    print(n,"pairs",len(pp),"non-broom bucket pairs",sum(x[2]+y[2]>0 for x,y in pp))
    print(" retained:",pp,flush=True)
with (ws/"refined.pkl").open("wb") as f: pickle.dump(refined,f)
```
