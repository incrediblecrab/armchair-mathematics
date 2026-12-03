```python
import os, sys, tempfile, shutil, importlib.util, ctypes.util, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="g35_rel_"))
print("workspace", work, flush=True)
print("backends", {s: bool(importlib.util.find_spec(s)) for s in ("flint", "gmpy2", "numba", "sage")})
print("libraries", {s: ctypes.util.find_library(s) for s in ("flint", "gmp", "linbox")})
print("executables", {s: shutil.which(s) for s in ("g++", "Singular", "gp", "sage")}, flush=True)

(work / "blocks.py").write_text(r'''
from functools import lru_cache
from itertools import product, combinations
import numpy as np
from scipy.sparse import coo_matrix, save_npz, load_npz
from pathlib import Path
root = Path(__file__).parent
r = (0,0,1,1,2)
base = 32
perms = [(0,1,2,3,4), (1,0,2,3,4), (0,1,3,2,4), (1,0,3,2,4)]

@lru_cache(None)
def mons(x,y):
    if min(x,y)<0 or x+y<sum(r) or (x+y-sum(r))%3: return ()
    out = []
    def visit(h,x,y,a):
        if h==4:
            if (x+y)%3==r[h]: out.append(a+(base*x+y,))
            return
        for i in range(x+1):
            for j in range((r[h]-i)%3,y+1,3):
                visit(h+1,x-i,y-j,a+(base*i+j,))
    visit(0,x,y,())
    return tuple(out)

def build(x,y,s,t):
    chars = (1,s,t,s*t)
    @lru_cache(None)
    def canon(a,h=-1):
        keys = [(tuple(a[i] for i in p), p[h] if h>=0 else -1) for p in perms]
        k = min(keys)
        signs = {v for z,v in zip(keys,chars) if z==k}
        return k, signs.pop() if len(signs)==1 else 0
    @lru_cache(None)
    def reps(i,j):
        return tuple(a for a in mons(i,j) if canon(a)==((a,-1),1))
    orders = [(i,j) for n in range(3,x+y-sum(r)+1,3)
                     for j in range(n+1) for i in (n-j,) if i<=x and j<=y]
    def add(a,h,d):
        return a[:h]+(a[h]+base*d[0]+d[1],)+a[h+1:]
    def matrix(entries,m,n):
        if not entries: return coo_matrix((m,n),dtype=np.int32).tocsc()
        i,j,v=zip(*entries)
        z=coo_matrix((np.array(v,np.int32),(i,j)),shape=(m,n)).tocsc()
        z.eliminate_zeros()
        return z
    out = {a:k for k,a in enumerate(reps(x,y))}
    tagged = {}
    src = {}
    ja,aa,bb = [],[],[]
    for d in orders:
        for a in reps(x-d[0],y-d[1]):
            col = len(src)
            src[d,a] = col
            for h in range(5):
                b = add(a,h,d)
                k,v = canon(b,h)
                if v:
                    row = tagged.setdefault(k,len(tagged))
                    ja.append((row,col,v))
                (c,_),v = canon(b)
                if v:
                    row = out[c]
                    aa.append((row,col,v))
                    bb.append((row,col,v*(b[h]//base+b[h]%base)))
    A = matrix(aa,len(out),len(src))
    B = matrix(bb,len(out),len(src))
    J = matrix(ja,len(tagged),len(src))
    ka = []
    nK = 0
    for d,e in combinations(orders,2):
        for a in reps(x-d[0]-e[0],y-d[1]-e[1]):
            for f,g,sign in ((d,e,1),(e,d,-1)):
                for h in range(5):
                    (b,_),v = canon(add(a,h,g))
                    if v: ka.append((src[f,b],nK,v*sign))
            nK += 1
    K = matrix(ka,len(src),nK)
    assert (A@K).nnz==0
    JK = (J@K).tocsc()
    JK.eliminate_zeros()
    path = root / ("%d_%d_%+d_%+d"%(x,y,s,t))
    path.mkdir(exist_ok=True)
    for name,M in (("A",A),("B",B),("J",J),("K",K),("JK",JK)):
        save_npz(path/(name+".npz"),M)
    return (len(out),len(src),len(tagged),nK), (A.nnz,J.nnz,JK.nnz)
''')
sys.path.insert(0,str(work))
from blocks import build
for xy in [(8,8),(10,9)]:
    for s,t in [(1,1),(1,-1),(-1,1),(-1,-1)]:
        start=time.monotonic()
        dims,nnz=build(*xy,s,t)
        print(xy,(s,t),"(output,source,tagged rows,K columns)",dims,
              "nnz(A,J,JK)",nnz,"seconds",round(time.monotonic()-start,2),flush=True)
```
