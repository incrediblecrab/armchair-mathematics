```python
from pathlib import Path
import sys, ctypes as C, ctypes.util, itertools
from collections import Counter
import numpy as np

work = Path("axial-b3-4_1s6mrb").resolve()
sys.path.insert(0, str(work))
from core import *
H = np.load(work/"supports.npy")
profiles = np.unique(H.reshape(-1,26), axis=0)
print("distinct support rows:",len(profiles))
def orbit_key(row):
    return min(bytes(row[[ri[act(g,r)] for r in R]].astype(np.int8)) for g in G)
print("signed-permutation orbits of rows:",len({orbit_key(row) for row in profiles}))
print("distinct rows per top:",dict(sorted(Counter(len(np.unique(a,axis=0)) for a in H).items())))
print("libisl symbols:",end=" ")
lib=C.CDLL(ctypes.util.find_library("isl"))
print({s:hasattr(lib,"isl_"+s) for s in ("set_read_from_str","set_coalesce","set_is_empty",
      "set_apply","set_lexmax","set_subtract","set_union","set_gist","set_make_disjoint",
      "set_remove_redundancies","set_simple_hull","map_reverse","ctx_alloc")})

# For p_i=eps_i*u_i and 2n=sum(u)+2d, exact upper/lower
# mirror indices relative to p are nominal endpoint + bounded correction.
# Check every coefficient of the correction slacks, not just sample points.
epss=list(itertools.product((-1,1),repeat=3))
ms=[]
for eps,a,(b,f),sign in itertools.product(epss,A,(),(-1,1)):
    pass
for eps in epss:
    for a,(b,f) in zip(A,mirrors):
        for sign in (-1,1):
            B=tuple(sign*i for i in b)
            # Absolute value of nominal extreme j in p+j*B.
            coeff=np.array([1]+[int(e*bi<0) for e,bi in zip(eps,B)])
            for r in R:
                m=dot(r,B)
                if m<=0: continue
                residual=np.array([2]+[1-e*t for e,t in zip(eps,r)])-m*coeff
                assert min(residual)>=0
                ms.append((m,tuple(residual)))
            assert any(m==2 and all(v==0 for v in rem) for m,rem in ms[-sum(dot(r,B)>0 for r in R):])
print("endpoint residual coefficient range:",min(min(z) for _,z in ms),max(max(z) for _,z in ms))
print("slope-1 residual d coefficients:",set(z[0] for m,z in ms if m==1))

# Benchmark exact cell computation, with orientation changes already absorbed
# into the support row. d>=5 is automatically positive: axis-orthogonal
# constraints pass, each endpoint correction is at least -2, and
# q >= 8*d+9-36-(ell(w)-10*n) >= 8*d-36.
import time
u=np.array(list(itertools.product(range(5),range(9),range(9),range(9))),dtype=np.int16)
rr=np.array(R,dtype=np.int16)
rhs=u[:,0,None]*2+u[:,1:]@(1-rr).T
N=2*u[:,0]+u[:,1:].sum(axis=1)
assert max(length(top(v,h,3))-30 for v,h in reps)<=9
def counts(row,B):
    m=rr@B
    z=rhs+row
    hi=(z[:,m>0]//m[m>0]).min(axis=1)
    lo=(z[:,m<0]//(-m[m<0])).min(axis=1)
    return np.where((z[:,m==0]>=0).all(axis=1),np.maximum(0,1+hi+lo),0)
t0=time.perf_counter()
for row in profiles[:min(len(profiles),40)]:
    for b,f in mirrors:
        counts(row,np.array(b,dtype=np.int16))
print("seconds for",min(len(profiles),40)*9,"mirror tables:",round(time.perf_counter()-t0,3))
transforms=[[ri[tuple(e*i for e,i in zip(eps,r))] for r in R] for eps in epss]
ghat=np.unique(np.concatenate([profiles[:,tr] for tr in transforms]),axis=0)
print("distinct orthant-normalized rows:",len(ghat),
      "estimated int8 mirror table MiB:",round(len(ghat)*9*len(u)/2**20,1))
```
