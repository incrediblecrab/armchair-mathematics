```python
import ctypes.util
import importlib.util
import itertools as it
import shutil
import tempfile
from pathlib import Path
from functools import lru_cache

work = Path(tempfile.mkdtemp(prefix="unitweyl_"))
print("workspace", work)
print("libraries", {s:ctypes.util.find_library(s) for s in ("isl","z3","ppl","glpk","gmp","cddgmp","normaliz")})
print("modules", {s:bool(importlib.util.find_spec(s)) for s in ("islpy","z3","ppl","sage","cdd","pysat","numba")})
print("programs", {s:shutil.which(s) for s in ("z3","isl","barvinok_count","Normaliz","4ti2-zsolve","g++")})

core = r'''
import itertools as it
import numpy as np
from functools import lru_cache

# LR coordinates: boundary lambda followed by N[r,l], 0 <= l <= r < n.
def model(n):
    E=np.eye(n+n*(n+1)//2,dtype=int)
    L=E[:n]; zero=0*L[0]
    N=[[E[n+r*(r+1)//2+l] if 0<=l<=r else zero for l in range(n)] for r in range(n)]
    def shape(r,s): return sum(N[r][:s],L[r])
    def pref(r,l): return sum((N[t][l] for t in range(r+1)),zero)
    M=np.array([pref(n-1,l) for l in range(n)])
    V=np.array([shape(r,n) for r in range(n)])
    R={}
    for r in range(n):
        for l in range(r):
            R["N",r,l]=N[r][l]
    for r in range(1,n):
        for l in range(r):
            R["C",r,l]=shape(r-1,l)-shape(r,l+1)
            R["B",r,l]=pref(r-1,l)-pref(r,l+1)
    def defects(i,j):
        k=i+j
        D=([("C",i+s,s-1) for s in range(1,j+1)]
           +[("B",k,l) for l in range(j,k)]
           +[("N",r,j) for r in range(k+1,n)])
        assert len(D)==n-1 and np.array_equal(sum(R[d] for d in D),L[i]+M[j]-V[k])
        return D
    return L,M,V,R,defects

# For r-subsets of [0,n), the Schubert partition is reversed(I[t]-t).
# Count LR fillings directly, stopping at two since only c=1 is needed.
@lru_cache(None)
def lr2(A,B,C):
    if sum(A)+sum(B)!=sum(C) or any(x>y for x,y in zip(A,C)): return 0
    cells=[(r,c) for r in range(len(C)) for c in reversed(range(A[r],C[r]))]
    used=[0]*len(B); T={}
    def rec(t):
        if t==len(cells): return 1
        r,c=cells[t]; total=0
        for l in range(T.get((r-1,c),-1)+1,min(r,T.get((r,c+1),len(B)-1))+1):
            if used[l]==B[l] or (l and used[l]==used[l-1]): continue
            used[l]+=1; T[r,c]=l; total+=rec(t+1); used[l]-=1; del T[r,c]
            if total>=2:return 2
        return total
    return rec(0)

def horns(n):
    H=[]
    for r in range(1,n):
        S=list(it.combinations(range(n),r))
        P={I:tuple((v-t) for t,v in reversed(list(enumerate(I)))) for I in S}
        by={}
        for K in S:by.setdefault(sum(P[K]),[]).append(K)
        for t,I in enumerate(S):
            for J in S[t:]:
                for K in by.get(sum(P[I])+sum(P[J]),()):
                    if lr2(P[I],P[J],P[K])==1:
                        H.append((I,J,K))
                        if I!=J:H.append((J,I,K))
    return H
'''
(work/"core.py").write_text(core)
exec(core)
L,M,V,R,defects=model(8)
reps=[(a,b,7-a-b) for a in range(8) for b in range(a,8) if b<=7-a-b]
print("Weyl orbit representatives (zero-based symmetric indices), seven exact slacks")
for i,j,h in reps: print((i,j,h),defects(i,j))
for i in range(8):
    for j in range(8-i): defects(i,j)
H=horns(8)
from collections import Counter
import pickle
print("Horn counts",sorted(Counter(len(I) for I,J,K in H).items()),"total",len(H))
assert len(H)==8499
(work/"horns.pkl").write_bytes(pickle.dumps(H))
```
