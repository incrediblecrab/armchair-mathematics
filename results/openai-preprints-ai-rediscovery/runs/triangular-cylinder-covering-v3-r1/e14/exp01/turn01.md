```python
import itertools as it
import math
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Vertices (+/-1/2,0,0), (0,+/-1/2,1) in a chart of metric diag(1,1,1/2).
# The physical mass unit is J*h^2, J=1/sqrt(2), h=1/(4*N).
N = 8
axes = np.array([(1,0,0),(0,1,0),(3,1,1),(-2,-2,1),(-2,2,1)])
# Grid steps (h,h,4h): oblique physical chart slopes are
# (3/4,1/4), (-1/2,-1/2), (-1/2,1/2).
F = np.array([(0,0,0),(1,0,0),(1,1,0),(2,1,0),
              (2,1,1),(0,1,1),(0,0,1)])
cells = np.array([(i,j,k) for k in range(N)
                  for i in range(-2*(N-k-1),2*(N-k-1))
                  for j in range(-2*k,2*k)], dtype=int)
nc = len(cells)

def proj(z,d):
    x,y,k = map(int,z)
    a,b,_ = axes[d]
    if d == 0: return (y,k)
    if d == 1: return (x,k)
    return (x-int(a)*k,y-int(b)*k)

# A column of D is the projected density of unit mass uniformly translated
# inside one grid cell. D has been multiplied by 6 to have integer entries.
# Horizontal projections are constant on pixels. For an oblique projection
# (X,Y)=(x-a*k,y-b*k) in grid units, density is the length of the interval
# {0<=s<=1 : 0<=X+a*s<=1, 0<=Y+b*s<=1}, relative to the projected origin.
# It is continuous piecewise affine with walls X integer, Y integer, and
# b*X-a*Y in gcd(a,b)*Z. The sampling grid contains ALL wall intersections.
def stencil(d):
    if d < 2: return [(0,0,6)],1,1
    a,b = map(int,axes[d,:2])
    g = math.gcd(abs(a),abs(b))
    dx,dy = abs(b)//g,abs(a)//g
    out = []
    for I in range(min(0,-a)*dx,(1+max(0,-a))*dx+1):
        for L in range(min(0,-b)*dy,(1+max(0,-b))*dy+1):
            X,Y = Q(I,dx),Q(L,dy)
            l,r = sorted([-X/a,(1-X)/a])
            u,v = sorted([-Y/b,(1-Y)/b])
            t = min(Q(1),r,v)-max(Q(0),l,u)
            if t > 0:
                assert (6*t).denominator == 1
                out.append((I,L,int(6*t)))
    return out,dx,dy

P = np.empty((nc,5),dtype=np.int32)
rr,cc,vv,rd = [],[],[],[]
nproj = 0
for d in range(5):
    keys = [proj(z,d) for z in cells]
    pmap = {q:nproj+i for i,q in enumerate(sorted(set(keys)))}
    nproj += len(pmap)
    P[:,d] = [pmap[q] for q in keys]
    st,dx,dy = stencil(d)
    rowmap = {}
    for (x,y),j in pmap.items():
        for I,L,w in st:
            q = (dx*x+I,dy*y+L)
            if q not in rowmap:
                rowmap[q] = len(rd)
                rd.append(d)
            rr.append(rowmap[q]); cc.append(j); vv.append(w)
D = sparse.csc_matrix((vv,(rr,cc)),shape=(len(rd),nproj),dtype=np.int64)
rd = np.array(rd)
rhs = np.array([24.,24.,4*math.sqrt(2),6.,6.])[rd]

def incidence(columns):
    lens = [len(c) for c in columns]
    indices = np.concatenate(columns)
    return sparse.csc_matrix((np.ones(len(indices),dtype=np.int64),indices,
                              np.r_[0,np.cumsum(lens)]),
                             shape=(nproj,len(lens)))

A0 = D @ incidence(list(P))
def solve(A, rewards):
    res = linprog(-rewards,A_ub=A,b_ub=rhs,bounds=(0,None),method="highs")
    assert res.success,res.message
    return -res.fun,res.x,-res.ineqlin.marginals

benchmark = 4*N*N
matching_cap = 16*sum(min(k,N-1-k) for k in range(N))
value,x,dual = solve(A0,np.ones(nc))
print("whole cells, arrangement rows, half-area benchmark, eroded matching cap:",
      nc,len(rhs),benchmark,matching_cap)
print("singleton LP:",value,"fraction of benchmark:",value/benchmark)

# Validated rational dual upper bound for the singleton comparison, rounding
# the first oblique RHS upwards rather than trusting its floating-point value.
den = 10**7
yc = np.ceil(np.maximum(dual,0)*den+1e-7).astype(np.int64)
low = int(min(A0.T @ yc))
unitcap = np.array([24*den,24*den,math.isqrt(32*den**2)+1,6*den,6*den],
                   dtype=np.int64)[rd]
assert low > 0
single_ub = Q(sum(int(a)*int(b) for a,b in zip(unitcap,yc)),den*low)
print("certified singleton upper:",single_ub)

# Translate each motif by exactly the same random offset throughout the cell.
# Enumerate unit-step motifs from every ordered, signed independent triple.
templates = set()
for tri in it.permutations(range(5),3):
    ax = axes[list(tri)]
    if not round(np.linalg.det(ax)): continue
    for signs in it.product([-1,1],repeat=3):
        v = (F*np.array(signs)) @ ax
        anchor = min(map(tuple,v))
        templates.add(tuple(sorted(map(tuple,v-np.array(anchor)))))
lo,hi = cells.min(axis=0),cells.max(axis=0)
grid = np.full(tuple(hi-lo+1),-1,dtype=np.int32)
grid[tuple((cells-lo).T)] = np.arange(nc)
groups = []
for T in sorted(templates):
    T = np.array(T)
    mask = ((cells+T.min(axis=0)>=lo)&(cells+T.max(axis=0)<=hi)).all(axis=1)
    if not mask.any(): continue
    coords = cells[mask,None,:]+T[None,:,:]-lo
    idx = grid[coords[:,:,0],coords[:,:,1],coords[:,:,2]]
    idx = idx[(idx>=0).all(axis=1)]
    if not len(idx): continue
    # Merge coincident projections BEFORE charging; the equality pattern
    # depends on T and the menu axis, not the translation.
    reps = [np.unique(P[idx[0],d],return_index=True)[1] for d in range(5)]
    groups.append((idx,reps))
print("orientations with placements, total placements:",
      len(groups),sum(len(idx) for idx,_ in groups))

used = set()
extra = []
A = A0
for step in range(9):
    pcost = D.T @ dual
    candidates = []
    cheapest = float("inf")
    for g,(idx,reps) in enumerate(groups):
        cost = sum(pcost[P[idx[:,r],d]].sum(axis=1) for d,r in enumerate(reps))
        cheapest = min(cheapest,float(cost.min()))
        for j in np.flatnonzero(cost<4-1e-7):
            if (g,int(j)) not in used:
                candidates.append((float(cost[j]),g,int(j)))
    print("round",step,"mixture",round(value,9),"minimum motif dual charge",
          round(cheapest,9),"violations",len(candidates))
    if not candidates or step == 8 or value >= matching_cap-1e-8: break
    import heapq
    for _,g,j in heapq.nsmallest(96,candidates):
        idx,reps = groups[g]
        col = np.concatenate([P[idx[j,r],d] for d,r in enumerate(reps)])
        assert len(np.unique(col)) == len(col)
        extra.append(col)
        used.add((g,j))
    A = sparse.hstack([A0,D @ incidence(extra)],format="csc")
    value,x,dual = solve(A,np.r_[np.ones(nc),np.full(len(extra),4.)])

# Integer validation at every arrangement row. Rounding down weights and
# repairing any solver residual produces a genuine continuous certificate.
weights = np.floor(np.maximum(x,0)*den).astype(np.int64)
caps = np.array([24*den,24*den,math.isqrt(32*den**2),6*den,6*den],
                dtype=np.int64)[rd]
load = A @ weights
if np.any(load>caps):
    shrink = min(Q(int(c),int(l)) for c,l in zip(caps,load) if l>c)
    weights = np.array([int(shrink*int(w)) for w in weights],dtype=np.int64)
assert np.all(A @ weights <= caps)
lb = Q(int(weights[:nc].sum()+4*weights[nc:].sum()),den)
print("certified mixture lower:",lb,"fraction of benchmark:",lb/benchmark,
      "strict gain over certified singleton upper:",lb>single_ub)
print("nonzero motif weights:",np.count_nonzero(weights[nc:]))
```
