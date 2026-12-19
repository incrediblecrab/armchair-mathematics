```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations
from functools import lru_cache
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which
import pickle
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

work = Path(mkdtemp(prefix="hive8defect_", dir=".")).resolve()
print("Workspace:", work, flush=True)
print("Projection backends:",
      {x: bool(find_spec(x)) for x in ("islpy", "z3", "PyNormaliz", "ppl")},
      {x: find_library(x) for x in ("isl", "z3", "ppl")},
      {x: which(x) for x in ("isl_polyhedron_sample", "Normaliz", "z3")}, flush=True)

n = 8
V = [(i, j) for j in range(n + 1) for i in range(n + 1 - j)]
ix = {p: k for k, p in enumerate(V)}
edges = {}
def triangle(a, b, c):
    for p, q, t in ((a,b,c), (b,c,a), (c,a,b)):
        edges.setdefault(tuple(sorted((ix[p],ix[q]))), []).append(ix[t])
for i,j in V:
    if i+j < n:
        triangle((i,j),(i+1,j),(i,j+1))
    if i+j < n-1:
        triangle((i+1,j),(i,j+1),(i+1,j+1))
rh = [(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
R = np.zeros((len(rh),len(V)),dtype=np.int64)
for s,(a,b,c,d) in enumerate(rh):
    R[s,[a,b,c,d]] = [1,1,-1,-1]
assert R.shape == (84,45)

# Side weights in counterclockwise order are lambda, mu, -reverse(nu).
paths = [[(i,0) for i in range(9)], [(8-j,j) for j in range(9)],
         [(0,8-j) for j in range(9)]]
D = np.zeros((3,8,45),dtype=np.int64)
for side,path in enumerate(paths):
    for t,(a,b) in enumerate(zip(path,path[1:])):
        D[side,t,[ix[a],ix[b]]] = [-1,1]
def bits(m):
    return [i for i in range(8) if m>>i&1]
def rev(m):
    return int(f"{m:08b}"[::-1],2)
def part(m):
    return tuple(reversed([p-t for t,p in enumerate(bits(m))]))

# Direct reverse-row LR rule; stop at two since only c=1 defines a facet here.
@lru_cache(None)
def lr2(a,b,c):
    if sum(a)+sum(b)!=sum(c) or any(x>z for x,z in zip(a,c)):
        return 0
    cells = [(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    used = [0]*len(b)
    tab = {}
    def go(t):
        if t==len(cells):
            return 1
        i,j=cells[t]
        lo=tab.get((i-1,j),-1)+1
        hi=tab.get((i,j+1),len(b)-1)
        total=0
        for v in range(lo,hi+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]):
                continue
            used[v]+=1
            tab[i,j]=v
            total+=go(t+1)
            del tab[i,j]
            used[v]-=1
            if total>=2:
                return 2
        return total
    return go(0)

def canon(f):
    g=tuple(sorted(f))
    h=tuple(sorted(255^rev(m) for m in f))
    return min((g,h),key=lambda x:(x[0].bit_count(),x))

facets=set()
for r in range(1,8):
    masks=[sum(1<<p for p in s) for s in combinations(range(8),r)]
    parts={m:part(m) for m in masks}
    bysize={}
    for m in masks:
        bysize.setdefault(sum(parts[m]),[]).append(m)
    for i in masks:
        for j in masks:
            if j<i:
                continue
            for k in bysize.get(sum(parts[i])+sum(parts[j]),[]):
                if lr2(parts[i],parts[j],parts[k])==1:
                    facets.update(((i,j,rev(k)),(j,i,rev(k))))
reps=sorted({canon(f) for f in facets},key=lambda f:(f[0].bit_count(),f))
assert all(f in facets for f in reps)
print("Ordered facets by rank:", sorted(Counter(f[0].bit_count() for f in facets).items()))
print("Orbits by representative rank:", sorted(Counter(f[0].bit_count() for f in reps).items()),
      flush=True)

inside=[ix[p] for p in V if min(*p,8-sum(p))>0]
outside=[k for k in range(45) if k not in inside]
def horn(f):
    return sum(D[t,bits(m)].sum(axis=0) for t,m in enumerate(f))

# Floating optimization only proposes a set S. Its certificate is the
# integer identity sum(R[s] for s in S) == horn(f), checked coefficientwise.
def support(f):
    h=horn(f)
    r=f[0].bit_count()
    obj=np.random.default_rng(sum(m<<(8*t) for t,m in enumerate(f))).random(84)
    def check(x):
        if x is None:
            return None
        S=tuple(np.flatnonzero(x>0.5).tolist())
        if len(S)==r*(8-r) and np.array_equal(R[list(S)].sum(axis=0),h):
            return S
    lp=linprog(obj,A_eq=R.T,b_eq=h,bounds=(0,1),method="highs")
    S=check(lp.x)
    if S is not None:
        return S,0
    opt=milp(obj,integrality=np.ones(84),bounds=Bounds(0,1),
             constraints=LinearConstraint(R.T,h,h))
    S=check(opt.x)
    assert S is not None, (f,opt.message)
    return S,1

# Eliminate all fixed-rhombus equations at once, keeping the boundary free.
# Appending the identity computes all single-defect right-hand sides. Only
# unimodular row operations and unit pivots are accepted.
def eliminate(S):
    m=len(S)
    A=np.column_stack((R[list(S)],np.eye(m,dtype=np.int64)))
    avail=set(inside)
    piv=[]
    for k in range(m):
        opts=[(np.count_nonzero(A[k:,q])*np.count_nonzero(A[t,:45]),q,t)
              for q in avail for t in range(k,m) if abs(A[t,q])==1]
        if not opts:
            break
        _,q,t=min(opts)
        A[[k,t]]=A[[t,k]]
        A[k]*=A[k,q]
        col=A[:,q].copy()
        col[k]=0
        A-=col[:,None]*A[k]
        piv.append(q)
        avail.remove(q)
    if np.any(A[len(piv):,inside]):
        return None
    # Verify the transformation exactly, including its action on the RHS.
    assert np.array_equal(A[:,45:] @ R[list(S)], A[:,:45])
    assert np.array_equal(A[:len(piv),piv],np.eye(len(piv),dtype=int))
    return piv,A

db={}
stats=Counter()
for f in reps:
    S,ip=support(f)
    el=eliminate(S)
    stats[(f[0].bit_count(),len(S),None if el is None else 21-len(el[0]),ip)]+=1
    if el is not None:
        piv,A=el
        k=len(piv)
        assert k==len(S)-1
        sgn=int(A[k,45])
        assert abs(sgn)==1 and np.all(A[k,45:]==sgn)
        assert np.array_equal(A[k,:45],sgn*horn(f))
    db[f]=(S,el)
with (work/"catalog.pkl").open("xb") as fp:
    pickle.dump(dict(V=V,R=R,D=D,inside=inside,outside=outside,
                     facets=sorted(facets),db=db),fp,protocol=5)
print("Certificates (rank, defect locations, free interior heights, needed MILP):")
for key,val in stats.items():
    print(key,val)
print("Retained catalog:",work/"catalog.pkl",flush=True)
```
