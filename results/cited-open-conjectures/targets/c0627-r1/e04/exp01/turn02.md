```python
from pathlib import Path
import sys, itertools, shutil
import numpy as np
work=Path("/tmp/egz96_r047eqz3")
sys.path.insert(0,str(work))
from search96 import *
print("C++ compiler:",shutil.which("g++") or shutil.which("clang++"),flush=True)

# Canonical supports for the first pass, which uses only margins divisible
# by 16 and therefore permits arbitrary row/column permutations and transpose.
perms=list(itertools.permutations(range(5)))
maps=np.array([[sum((m>>p[i]&1)<<i for i in range(5)) for m in range(32)]
               for p in perms],dtype=np.int32)
def codes(rows):
    a=np.sort(maps[:,rows],axis=1)
    return a@np.array([1,32,1024,32768,1048576],dtype=np.int64)
def transpose(rows):
    return tuple(sum((v>>j&1)<<i for i,v in enumerate(rows)) for j in range(5))
reps=set()
for rows in itertools.combinations_with_replacement(range(32),5):
    if sum(m.bit_count() for m in rows)!=17: continue
    c=int(codes(rows).min())
    if c!=sum(v<<(5*i) for i,v in enumerate(rows)): continue
    reps.add(min(c,int(codes(transpose(rows)).min())))
reps=sorted(reps)
np.save(work/"reps.npy",reps)
print("unlabeled 17-supports",len(reps),flush=True)

def vbound(S,B,width):
    # Box in the ten vertex quarter-cap totals, not the 25 cell entries.
    # Only use the condition that at most two quarter-caps vanish on S.
    n=rect(S)
    base=np.maximum.reduce([0*n,n-2,35-3*(17-n)])
    rows=B.sum(1); cols=B.sum(0)
    def side(v,d):
        l=np.maximum((v//width)*width,d-2)
        u=np.minimum((v//width+1)*width-1,3*d)
        return l,u
    lr,ur=side(rows,S.sum(1)); lc,uc=side(cols,S.sum(0))
    def subset(l,u):
        return np.maximum(H@l,35-(1-H)@u)
    sr=subset(lr,ur); sc=subset(lc,uc)
    # Row-wise and column-wise upper capacities outside the rectangle.
    nr=S@H.T; nc=H@S
    rl=np.maximum(nr-2,lr[:,None]-3*nr[:,::-1])
    cl=np.maximum(nc-2,lc[None,:]-3*nc[::-1,:])
    b=np.maximum.reduce([base,H@np.maximum(0,rl),np.maximum(0,cl)@H.T,
                         sr[:,None]+sc[None,:]-35+base[::-1,::-1],
                         sr[:,None]-3*n[:,::-1],sc[None,:]-3*n[::-1,:]])
    return np.maximum(n,4*b+3*n-np.minimum(5,3*n))
def lookup(L,rows,cols,only0):
    if not only0: return find(L,rows,cols)
    ri=np.flatnonzero(np.all(U%16==0,axis=1)&np.all(U<=L[one,31],axis=1))
    ci=np.flatnonzero(np.all(U%16==0,axis=1)&np.all(U<=L[31,one],axis=1))
    if not len(ci): return None
    for r in ri[np.argsort(((U[ri]-rows)**2).sum(1))]:
        good=np.all(T[ci]<=(96+L-T[r,:,None]).min(axis=0),axis=1)
        if good.any(): return int(r),int(ci[good.argmax()])
rng=np.random.default_rng(128382)
stats=Counter()
zero_fail=None
for i in range(900):
    S,B,M=draw(rng,15+i%3,stress=bool((i//3)%2))
    E=rect(M); rows=M.sum(1)*96/186; cols=M.sum(0)*96/186
    for key,L in [('actual',E)]+[(w,vbound(S,B,w)) for w in (8,4,2,1)]:
        assert (L<=E).all()
        found=lookup(L,rows,cols,True)
        stats[key,'both zero residues']+=int(found is not None)
        if key=='actual' and found is None and zero_fail is None:
            zero_fail=M.copy()
        stats[key,'unrestricted']+=int(found is not None or find(L,rows,cols) is not None)
print("out of 900:",dict(stats))
print("first failure of zero-residue pairs alone:",None if zero_fail is None else zero_fail.tolist())
```
