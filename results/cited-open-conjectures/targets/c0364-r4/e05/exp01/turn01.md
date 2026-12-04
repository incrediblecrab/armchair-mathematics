```python
import os, tempfile, shutil, importlib.util, ctypes.util
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="ktt7_"))
src = r'''
import itertools
import numpy as np

n = 7
V = [(i,j) for i in range(n+1) for j in range(n+1-i)]
I = [p for p in V if min(*p,n-sum(p)) > 0]
R = []
for a,b in [((1,0),(0,1)), ((0,1),(-1,1)), ((-1,1),(-1,0))]:
    for i,j in V:
        x=(i+a[0],j+a[1]); y=(i+b[0],j+b[1])
        z=(x[0]+b[0],x[1]+b[1])
        if x in V and y in V and z in V:
            R.append((x,y,(i,j),z))
F=np.array([[int(v==x)+int(v==y)-int(v==p)-int(v==z)
             for v in V] for x,y,p,z in R],dtype=np.int8)
D=F[:,[V.index(p) for p in I]]
assert D.shape==(63,15)
N=(1<<15)-1
ids=np.arange(1,N+1,dtype=np.uint32)
B=((ids[:,None]>>np.arange(15,dtype=np.uint32))&1).astype(np.int8)
DB=B@D.T
moves=np.concatenate((DB,-DB))
allmoves=(1<<(2*N))-1

def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

# A bit is a signed nonempty indicator W. Intersect exactly those
# conditions D_i W >= -s_i that are not automatic for such moves.
ok=[[bits(moves[:,r]>=-k) for r in range(63)] for k in (0,1)]
def feasible(s,stop=0):
    f=allmoves
    for k in (0,1):
        for r in np.flatnonzero(s==k):
            f &= ok[k][r]
        if f.bit_count()<=stop:
            break
    return f

# S3 permutes barycentric coordinates, preserving every obtuse-minus-
# acute rhombus inequality. Reflections do not negate the hive.
perm=[]
for pi in itertools.permutations(range(3)):
    def coord(p):
        t=(*p,n-sum(p))
        return (t[pi[0]],t[pi[1]])
    perm.append([I.index(coord(p)) for p in I])

def orbit(m):
    return {sum(1<<p[i] for i in range(15) if (m>>i)&1) for p in perm}

def screen():
    from collections import Counter
    seen=set(); survivors=[]; counts=Counter(); weighted=Counter()
    for m in range(1,N+1):
        if m in seen: continue
        orb=orbit(m); seen.update(orb)
        u=DB[m-1]; s=np.abs(u)
        # Every actual midpoint has slack >= |DU| componentwise.
        # At A only +/-U are allowed. At A+U only -U is allowed
        # among signed indicators, and at A-U only +U is allowed.
        outcome="survives"
        if feasible(s,2).bit_count()>2:
            outcome="fourth_from_A"
        elif feasible(s+u,1).bit_count()>1:
            outcome="fourth_from_AplusU"
        elif feasible(s-u,1).bit_count()>1:
            outcome="fourth_from_AminusU"
        else:
            survivors.append(m)
        counts[outcome]+=1; weighted[outcome]+=len(orb)
    assert len(seen)==N
    return survivors,dict(counts),dict(weighted)
'''
(work/"h7.py").write_text(src)
import sys
sys.path.insert(0,str(work))
import h7
surv,counts,weighted=h7.screen()
(work/"survivors.txt").write_text("\n".join(map(str,surv))+"\n")
print("workspace",work)
print("exact solver availability",
      {p:bool(importlib.util.find_spec(p)) for p in ("z3","pysat","cdd","ppl","swiglpk")},
      "libz3",ctypes.util.find_library("z3"),"z3 executable",shutil.which("z3"))
print("internal coordinates (mask bit 0 first)",h7.I)
print("binary chord tests, S3 orbits:",counts)
print("binary chord tests, before symmetry reduction:",weighted)
print("surviving orbit representatives, first 60:",surv[:60])
```
