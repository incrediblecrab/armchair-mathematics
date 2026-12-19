```python
from pathlib import Path
import sys, itertools as it, pickle
from collections import Counter
from functools import lru_cache
w=Path("/tmp/unitweyl_gk3kzeq7")
sys.path.insert(0,str(w))
from core import model

# First project the previously untested all-2 slice. A tableau with these
# row sizes depends on a lambda gap only through min(gap,2), so these
# cells are unbounded, not a largest-part cutoff.
slice_code=r'''
import itertools as it
from functools import lru_cache
from collections import Counter

def cost(g):
    run=ans=0
    for v in g:
        run=0 if v else run+1
        ans+=run
    return ans

@lru_cache(None)
def options(u,prev,g):
    ans=[]
    for a in range(8):
        if a and u[a]>=u[a-1]:continue
        v=list(u); v[a]+=1
        for b in range(a+1):
            if b and v[b]>=v[b-1]:continue
            if prev is not None:
                p,q=prev  # previous row in reading order, large then small
                if g==0 and (a<=p or b<=q):continue
                if g==1 and a<=q:continue
            vv=v.copy(); vv[b]+=1
            if vv[0]<=4 and not vv[7]:ans.append((tuple(vv),(a,b)))
    return ans

def allwords(g):
    states={((0,)*8,None):1}
    for r in range(8):
        nxt=Counter()
        for (u,p),n in states.items():
            for z in options(u,p,g[r-1] if r else 2):nxt[z]+=n
        states=nxt
    out=Counter()
    for (u,p),n in states.items():
        if u[0]==4:out[u]+=n
    return out

def mus():
    return [t[::-1] for t in it.combinations_with_replacement(range(5),8)
            if t[0]==0 and t[-1]==4 and sum(t)==16]

def gap(x):return tuple(a-b for a,b in zip(x,x[1:]))
'''
(w/"slicelib.py").write_text(slice_code)
exec(slice_code)
# All tableaux for fixed support at its componentwise minimum. Increasing
# any positive gap preserves every tableau here. Keep any cells on which
# that lower bound is not four; equality to a unit Weyl slack and the
# non-Weyl lower bounds will be applied when projecting defect classes.
tot=0; low=[]; best=None; best_arg=None; hist=Counter()
for g in it.product(range(2),repeat=7):
    G=cost(g)
    possible=[m for m in mus() if cost(gap(m))<=9 and 2*G+cost(gap(m))<=13]
    if not possible:continue
    out=allwords(g)
    for m in possible:
        pref=list(it.accumulate(x-2 for x in m))[:-1]
        if max(pref)<4 or len(set(pref))==1:continue
        c=out[m];hist[min(4,c)]+=1;tot+=1
        if best is None or c<best:best=c;best_arg=(g,m)
        if c<4:low.append((g,m,c))
print("all-2 slice, coarse-support lower bounds:",tot,sorted(hist.items()),
      "min",best,best_arg,"refinements needed",low[:4],flush=True)
(w/"low.pkl").write_bytes(pickle.dumps(low))

# Set up a second, size-independent projection. Parameterize a common
# boundary by seven gaps on each side and the trace, and use Horn
# saturation to test whether translating a four-hive fiber embeds it.
# The particularly small translations are triples of single columns.
import numpy as np
H=pickle.loads((w/"horns.pkl").read_bytes())
L,M,V,R,D=model(8)
reps=[(a,b,7-a-b) for a in range(8) for b in range(a,8) if b<=7-a-b]
def col(h):return tuple(int(i<h) for i in range(8))
def norm(x):return tuple(v-x[-1] for v in x)
# Columns with determinant shifts on the output. These hives are unique.
rays=[]
for a,b in it.product(range(8),repeat=2):
    if not(a or b):continue
    for k in range(min(a,b)+1):
        l=a+b-k
        if l>8:continue
        rays.append((col(a),col(b),tuple(x+y for x,y in zip(col(k),col(l)))))
def hs(t):
    x,y,z=t
    return np.array([sum(x[i]+y[j]-z[k] for i,j,k in zip(I,J,K)) for I,J,K in H],np.int16)
S=np.array([hs(t) for t in rays])
assert S.min()>=0
print("column-pair rays",len(rays),"per orbit: (#zero-Weyl, #unit-Weyl, #unit with max Horn <=2)")
for i,j,h in reps:
    v=np.array([x[i]+y[j]-z[i+j] for x,y,z in rays])
    print((i,j,h),int((v==0).sum()),int((v==1).sum()),int(((v==1)&(S.max(axis=1)<=2)).sum()))
np.savez(w/"rays.npz",rays=np.array(rays),S=S)
```
