```python
from pathlib import Path
import tempfile, shutil, importlib.util, ctypes.util
from collections import Counter

work = Path(tempfile.mkdtemp(prefix="axial-b3-", dir=".")).resolve()
print("work:", work)
print("modules:", {m: importlib.util.find_spec(m) is not None
                   for m in ("islpy", "z3", "pysmt", "ppl", "cffi", "numba")})
print("libraries:", {m: ctypes.util.find_library(m) for m in ("isl", "z3")})
print("executables:", {m: shutil.which(m) for m in ("cc", "c++", "z3", "isl")})

core = r'''
import itertools
from functools import lru_cache
import numpy as np

def act(g,p):
    return tuple(p[abs(i)-1] if i>0 else -p[-i-1] for i in g)
def comp(f,g):
    return act(f,g)
def inv(g):
    return tuple((g.index(i)+1 if i in g else -1-g.index(-i)) for i in (1,2,3))
def add(p,q):
    return tuple(a+b for a,b in zip(p,q))
def dot(p,q):
    return sum(a*b for a,b in zip(p,q))
def first(p):
    return next(i for i in p if i)
E=(1,2,3)
O=(0,0,0)
G=sorted(tuple(a*b for a,b in zip(perm,sign))
         for perm in itertools.permutations(E) for sign in itertools.product((-1,1), repeat=3))
gi={g:i for i,g in enumerate(G)}
S=[((1,1,0),(-2,-1,3)),(O,(2,1,3)),(O,(1,3,2)),(O,(1,2,-3))]
R=[r for r in itertools.product((-1,0,1), repeat=3) if r!=O]
ri={r:i for i,r in enumerate(R)}
A=[r for r in R if first(r)>0 and dot(r,r)<=2]
def left(s,x):
    a,f=S[s]; p,g=x
    return add(a,act(f,p)), comp(f,g)
I=np.array([[first(act(inv(g),a))<0 for a in A] for g in G], dtype=np.int16)
def length(x):
    p,g=x
    return sum(abs(dot(a,p)-int(e)) for a,e in zip(A,I[gi[g]]))
@lru_cache(None)
def word(x):
    l=length(x)
    if not l:
        assert x==(O,E)
        return ()
    for s in range(4):
        u=left(s,x)
        if length(u)==l-1:
            return (s,)+word(u)
    raise AssertionError(x)

sG=np.array([[gi[comp(f,g)] for g in G] for _,f in S])
sR=np.array([[ri[act(f,r)] for r in R] for _,f in S])
sC=np.array([[dot(a,r) for r in R] for a,_ in S], dtype=np.int16)
def support(w):
    # Maximize all 26 functionals over subwords, separately for each linear part.
    empty=-10000
    H=np.full((48,26),empty,dtype=np.int16)
    H[gi[E],:]=0
    for s in reversed(word(w)):
        h=H[sG[s][:,None],sR[s][None,:]]
        H=np.maximum(H,np.where(h==empty,empty,h+sC[s]))
    assert np.all(H>empty)
    return H
V=[tuple(d if j==i else 0 for j in range(3)) for i in range(3) for d in (-2,2)]
def top(v,h,n):
    return tuple(n*i for i in v),h
old={E,*[f for _,f in S[1:]]}
cases=[(v,h) for v in V for h in G if h not in old]
def inverse_case(c):
    v,h=c
    return act(inv(h),tuple(-i for i in v)),inv(h)
reps=[c for c in cases if c<=inverse_case(c)]
def mirror(a):
    d=dot(a,a)
    b=tuple(2*i//d for i in a)
    rows=[[int(i==j)-b[i]*a[j] for j in range(3)] for i in range(3)]
    f=tuple(next((j+1)*v for j,v in enumerate(row) if v) for row in rows)
    return b,f
mirrors=[mirror(a) for a in A]
'''
(work/"core.py").write_text(core)
exec(core)
H=np.stack([support(top(v,h,3))-6 for v,h in reps])
np.save(work/"supports.npy",H)
print("families, inverse representatives, self-inverse:",len(cases),len(reps),
      sum(c==inverse_case(c) for c in reps))
print("offset histogram:",dict(sorted(Counter(int(i) for i in H.ravel()).items())))
print("seed length histogram:",dict(sorted(Counter(length(top(v,h,3)) for v,h in reps).items())))
print("regression lengths:",
      length(((0,-6,0),(1,2,-3))),length(((-3,-1,-2),(1,-3,2))))
```
