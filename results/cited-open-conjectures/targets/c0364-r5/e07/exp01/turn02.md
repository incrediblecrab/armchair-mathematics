```python
from pathlib import Path
import sys, time
from itertools import product
from collections import Counter
import ctypes.util, shutil

work = Path("ktt_s8_aue8ht0k").resolve()
sys.path.insert(0,str(work))
from s8 import *

H,ids=horns()
pats=patterns()
print("local polyhedral tools", {k:shutil.which(k) for k in ("NmzIntegrate","4ti2","polymake","latte-count","Singular","g++")})
print("local polyhedral libraries", {k:ctypes.util.find_library(k) for k in ("normaliz","cddgmp","ppl","isl")})

# For each Horn triple, record the cuts necessary for each subset to take
# the first k positions of each equal-part block. These give a candidate
# smaller inequality description. Coverage using only these rows is a
# screening result, not a certificate until redundancy has been proved.
def need(I):
    S=set(I)
    return sum(1<<(j-1) for j in range(1,8) if j not in S and j+1 in S)

needmat=np.array([[need(u) for u in row] for row in ids],dtype=np.int16)
np.save(work/"needs.npy",needmat)
D=np.array([[(m>>j)&1 for j in range(7)] for m in range(128)],dtype=np.int16)
side=np.array([D@H[:,7*k:7*k+7].T for k in range(3)])
np.save(work/"side.npy",side)
sub=[np.array([j for j in range(128) if j&m==j],dtype=np.int16) for m in range(128)]
seeds=np.zeros((128,128,128),dtype=bool)
counts=Counter()
tick=time.monotonic()
for a,b,c in combinations_with_replacement(range(128),3):
    p=(a,b,c)
    if p!=canon(p): continue
    tr=triple(tuple(part(m) for m in p))
    if tr is None: continue
    if np.min(side[0,a]+side[1,b]+side[2,c])<0: continue
    w=len(lr(*tr,cap=4))
    counts[w]+=1
    if w==4:
        for i,j,k in orbit(p): seeds[i,j,k]=True
np.save(work/"four.npy",seeds)
print("binary-gap LR-positive seed orbits by capped count",sorted(counts.items()),"time",round(time.monotonic()-tick,2),flush=True)

# Test universal binary translations on the reduced-row screen, on every
# regenerated orbit. For b-g, designated gaps are automatically nonnegative.
def rowmask(p):
    return np.flatnonzero(((needmat & np.bitwise_not(p))==0).all(axis=1))
presults={}
bad=[]
hist=Counter()
for p in pats:
    R=rowmask(p)
    # This is an exact infeasibility certificate even without row reduction.
    if len(R) and np.any(~(H[R][:,gapvec(p)!=0]!=0).any(axis=1)):
        presults[p]=(-2,);hist["identically zero Horn row"]+=1; continue
    A,B,C=(sub[m] for m in p)
    u,v,w=np.nonzero(seeds[np.ix_(A,B,C)])
    u,v,w=A[u],B[v],C[w]
    if len(u):
        # Cheapest translations first. Search in batches to bound allocations.
        sizes=np.array([m.bit_count() for m in range(128)])
        order=np.argsort(sizes[u]+sizes[v]+sizes[w],kind="stable")
        found=None
        for sl in range(0,len(order),48):
            i=order[sl:sl+48]
            vals=(side[0][np.ix_(u[i],R)]+side[1][np.ix_(v[i],R)]+side[2][np.ix_(w[i],R)])
            ok=np.flatnonzero(np.all(vals<=8,axis=1))
            if len(ok):
                j=i[ok[0]]
                found=(int(u[j]),int(v[j]),int(w[j]))
                break
        if found is not None:
            presults[p]=found;hist["translation on reduced rows"]+=1;continue
    presults[p]=(-1,);bad.append(p);hist["no binary translation on reduced rows"]+=1
np.save(work/"screen.npy",np.array([[*p,*(v if len(v)==3 else v*3)] for p,v in presults.items()],dtype=np.int16))
print("screen",dict(hist),"elapsed",round(time.monotonic()-tick,2))
print("untranslated orbits by gap count",sorted(Counter(sum(m.bit_count() for m in p) for p in bad).items()))
print("first untranslated with >=12 gaps",[(p,len(rowmask(p))) for p in bad if sum(m.bit_count() for m in p)>=12][:30])
print("reduced row counts on s=8",np.percentile([len(rowmask(p)) for p in pats[::31]],[0,25,50,75,100]))
```
