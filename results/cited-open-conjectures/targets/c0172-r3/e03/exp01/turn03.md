```python
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Every nine-vertex disk with fixed hexagonal rim, up to relabeling interior
# vertices. Peel the unique triangle incident with the root edge (0,m-1).
@lru_cache(None)
def disks(m,t):
    if m == 2:
        return ((),) if t == 0 else ()
    out = []
    for q in range(1,m-1):
        for j in range(t+1):
            L = tuple(range(q+1)) + tuple(range(m,m+j))
            R = tuple(range(q,m)) + tuple(range(m+j,m+t))
            for a in disks(q+1,j):
                fa = tuple(tuple(L[v] for v in f) for f in a)
                for b in disks(m-q,t-j):
                    out.append(((0,q,m-1),) + fa +
                               tuple(tuple(R[v] for v in f) for f in b))
    if t:
        for a in disks(m+1,t-1):
            if not any(0 in f and m-1 in f for f in a):
                out.append(((0,m-1,m),) + a)
    return tuple(out)

def adjacency(F,n):
    N = [0]*n
    for f in F:
        z = sum(1<<v for v in f)
        for v in f:
            N[v] |= z ^ (1<<v)
    return N

# Core assignments in lexicographic order, fixing only the first seam color.
C = np.zeros((4**8,9),dtype=np.uint8)
iota = np.arange(len(C),dtype=np.uint32)
for i in range(1,9):
    C[:,i] = (iota >> (2*(8-i))) & 3
bits = np.left_shift(np.uint8(1),C)
pop = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
M = np.zeros((512,len(C)),dtype=np.uint8)
satisfies = np.empty_like(M,dtype=bool)
satisfies[0] = True
for n in range(1,512):
    b = n & -n
    M[n] = M[n^b] | bits[:,b.bit_length()-1]
    satisfies[n] = pop[M[n]] >= min(3,n.bit_count())

words = [w for w in product(range(4),repeat=5)
         if w[0]==0 and all(w[i]<=1+max(w[:i]) for i in range(1,5))]
stride = 257
low = sum(((1<<256)-1) << (stride*i) for i in range(len(words)))
high = sum(1 << (stride*i+256) for i in range(len(words)))
assert len(words)==51

# P=(0,1,2,3,4) in glued coordinates.
# A: attach ears at 1 and 3 along core edges (0,2),(2,4).
# B: attach an ear at 2 along (1,3).
# An internal ear contributes NO neighbors its opposite side lacks.
# Thus B must supply all credit at 1,3 and A must do so at 2.
# Neither side can satisfy the path interior by itself.
def projections(r):
    pos = (0,2,4) if r==3 else (0,1,3,4)
    z = np.arange(16**r,dtype=np.uint32)
    ms = [(z>>(4*(r-1-i))) & 15 for i in range(r)]
    out = []
    for w in words:
        k = 0
        for i in pos:
            k = 4*k+w[i]
        if r==3:
            ok = pop[ms[1] | (1<<w[1]) | (1<<w[3])] >= 3
            L,R = ms[0] | (1<<w[1]), ms[2] | (1<<w[3])
        else:
            ok = (pop[ms[1] | (1<<w[2])] >= 3) & (pop[ms[2] | (1<<w[2])] >= 3)
            L,R = ms[0],ms[3]
        # Only after the exact neighborhood masks have been computed:
        # any mask of size >=3 works against every opposite endpoint mask.
        L = np.where(pop[L]>=3,15,L)
        R = np.where(pop[R]>=3,15,R)
        out.append((k,np.where(ok,16*L+R,0).astype(np.uint8)))
    return out

compat = [sum(1<<j for j in range(256)
              if ((j//16)|(t//16)).bit_count()>=3 and
                 ((j%16)|(t%16)).bit_count()>=3) for t in range(256)]

@lru_cache(None)
def flags(r,vals):
    z = 0
    for v in vals:
        if v:
            z |= (1<<v) if r==3 else compat[v]
    return z

def catalog(Fs,r):
    pr = projections(r)
    counts,rep = Counter(),{}
    for F in Fs:
        N = adjacency(F,9)
        assert sum(n.bit_count() for n in N)==36 and len(F)==10
        idx = np.flatnonzero(np.logical_and.reduce([satisfies[N[u]] for u in range(r,9)]))
        code = (idx//(4**(9-r))).astype(np.uint32)
        for u in range(r):
            code = (code<<4) | M[N[u],idx]
        rows = np.unique(code)
        # Exact core rows + arbitrary colors of the new ears specify all
        # joint seam colors and all five individual neighborhood masks.
        starts = np.searchsorted(rows,np.arange(4**(r-1)+1,dtype=np.uint32)<<(4*r))
        masks = rows & ((1<<(4*r))-1)
        sig = 0
        for i,(k,lut) in enumerate(pr):
            vals = np.unique(lut[masks[starts[k]:starts[k+1]]]).tobytes()
            sig |= flags(r,vals) << (stride*i)
        # Only endpoints belong to the cores of BOTH disks: (0,4)
        # is the only chord that could be duplicated in the gluing.
        key = (bool(N[0] & (1<<(r-1))),sig)
        counts[key] += 1
        rep.setdefault(key,F)
    return counts,rep

def independently(a,b):
    A = (0,2,4,5,6,7,8,9,10)
    B = (0,1,3,4,11,12,13,14,15)
    F = ([tuple(A[u] for u in f) for f in a] + [(0,1,2),(2,3,4)] +
         [tuple(B[u] for u in f) for f in b] + [(1,2,3)])
    N = adjacency(F,16)
    mult = Counter(e for f in F for e in combinations(sorted(f),2))
    assert set(mult.values())=={1,2} and 16-len(mult)+len(F)==1
    rim = [e for e,d in mult.items() if d==1]
    assert len(rim)==7 and all(k==2 for k in Counter(v for e in rim for v in e).values())
    with Solver(name='g3') as sol:
        x = lambda v,k: 1+4*v+k
        for v in range(16):
            sol.add_clause([x(v,k) for k in range(4)])
            for j,k in combinations(range(4),2):
                sol.add_clause([-x(v,j),-x(v,k)])
            for T in combinations(range(4),min(3,N[v].bit_count())-1):
                sol.add_clause([x(u,k) for u in range(16) if N[v]&(1<<u)
                                for k in range(4) if k not in T])
        if not sol.solve():
            return dict(unrestricted_count=0,bounded_faces=F)
        model = set(sol.get_model())
        c = [next(k for k in range(4) if x(v,k) in model) for v in range(16)]
        deficit = sum(max(0,min(3,N[v].bit_count())-
                          len({c[u] for u in range(16) if N[v]&(1<<u)})) for v in range(16))
        assert not deficit
        return dict(coloring=''.join(map(str,c)),deficit=deficit)

Fs = disks(6,3)
print("hexagonal core disks",len(Fs),flush=True)
A,ra = catalog(Fs,3)
print("A interface signatures",len(A),flush=True)
B,rb = catalog(Fs,4)
print("B interface signatures",len(B),flush=True)
hist = Counter()
excluded = 0
best = 52
for ka,na in A.items():
    for kb,nb in B.items():
        if ka[0] and kb[0]:
            excluded += na*nb
            continue
        overlap = ka[1] & kb[1]
        q = ((overlap+low)&high).bit_count()
        hist[q] += na*nb
        if q < best:
            best,ex = q,(ra[ka],rb[kb])
        if q==0:
            print("EMPTY JOIN",ex,independently(*ex),flush=True)
            raise SystemExit
assert sum(hist.values())+excluded==len(Fs)**2
print(dict(glued_order=16,path_vertices=5,passed=sum(hist.values()),
           common_chord_exclusions=excluded,min_feasible_seam_types=best,
           pairs_attaining_min=hist[best],max_feasible_seam_types=max(hist),
           A_B_core_faces=ex,independent=independently(*ex)),flush=True)
```
