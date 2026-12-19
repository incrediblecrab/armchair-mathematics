```python
import itertools as it
from collections import Counter
import ctypes as C, ctypes.util
import numpy as np
from functools import lru_cache

# Rebuild from scratch: the previous run's directory was not visible.
E=(1,2,3); O=(0,0,0)
def act(g,p): return tuple(p[i-1] if i>0 else -p[-1-i] for i in g)
def inv(g): return tuple(g.index(i)+1 if i in g else -1-g.index(-i) for i in E)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
G=sorted(tuple(a*b for a,b in zip(p,s)) for p in it.permutations(E) for s in it.product((-1,1),repeat=3))
gi={g:i for i,g in enumerate(G)}
R=[r for r in it.product((-1,0,1),repeat=3) if r!=O]; ri={r:i for i,r in enumerate(R)}
def pos(r): return next(i for i in r if i)>0
A=[r for r in R if pos(r) and dot(r,r)<=2]
S=[((1,1,0),(-2,-1,3)),(O,(2,1,3)),(O,(1,3,2)),(O,(1,2,-3))]
def mirror(a):
    b=tuple(2*i//dot(a,a) for i in a)
    f=tuple(next((j+1)*v for j in range(3) if (v:=int(i==j)-b[i]*a[j])) for i in range(3))
    return b,f
mir=[mirror(a) for a in A]
neg=[[int(not pos(act(inv(g),a))) for a in A] for g in G]
def length(p,g): return sum(abs(dot(a,p)-e) for a,e in zip(A,neg[gi[g]]))
def word(p,g):
    out=[]
    while (l:=length(p,g)):
        for s,(b,f) in enumerate(S):
            z=tuple(x+y for x,y in zip(b,act(f,p))); h=act(f,g)
            if length(z,h)==l-1:
                out.append(s); p,g=z,h; break
        else: raise AssertionError
    return out
trans=np.array([[ri[act(g,r)] for r in R] for g in G])
sg=np.array([[gi[act(f,g)] for g in G] for _,f in S])
sc=np.array([[dot(b,r) for r in R] for b,_ in S])
def support(p,g):
    h=np.full((48,26),-10000); h[gi[E]]=0
    for s in reversed(word(p,g)):
        t=h[sg[s][:,None],trans[gi[S[s][1]]][None,:]]
        h=np.maximum(h,np.where(t==-10000,t,t+sc[s]))
    assert h.min()>-10000
    return h-6
old={E,*[f for _,f in S[1:]]}
V=[tuple(d*(i==j) for j in range(3)) for i in range(3) for d in (-2,2)]
def ic(v,h): return act(inv(h),tuple(-i for i in v)),inv(h)
reps=[(v,h) for v in V for h in G if h not in old and (v,h)<=ic(v,h)]
H=np.stack([support(tuple(3*i for i in v),g) for v,g in reps]).astype(np.int8)
rows=np.unique(H.reshape(-1,26),axis=0)
norm=np.unique(rows[:,trans].reshape(-1,26),axis=0)
print("families represented / distinct rows / normalized rows:",len(reps),len(rows),len(norm))
print("distinct rows per top:",dict(sorted(Counter(len(np.unique(h,axis=0)) for h in H).items())))
print("distinct normalized top lengths:",sorted(set(length(tuple(3*i for i in v),g)-30 for v,g in reps)))
lib=C.CDLL(ctypes.util.find_library("isl"))
print("ISL:",{s:hasattr(lib,"isl_"+s) for s in ("set_read_from_str","set_coalesce","set_is_empty","set_apply","set_subtract","set_union","set_gist","set_make_disjoint","set_remove_redundancies","set_simple_hull","map_reverse","ctx_alloc")})

# For d=n-|p|_1/2 and p in the nonnegative orthant, compute the exact
# difference between each directional count and its nominal width.
# Test saturation of this difference for every feasible row, not just
# those that arise at a few selected finite tops. An empty mirror slice
# is allowed, so saturated differences need not hold on infeasible rows.
rr=np.array(R,np.int16); B=np.array([b for b,f in mir],np.int16)
# Show the coefficients that can affect saturation of an endpoint.
coef=set()
for b in np.vstack((B,-B)):
    v=np.r_[1,(b<0).astype(int)]
    for r in rr:
        m=r@b
        if m<=0: continue
        z=np.r_[2,1-r]-m*v
        assert min(z)>=0
        coef.add((int(m),tuple(map(int,z))))
    assert any(r@b==2 and not np.any(np.r_[2,1-r]-2*v) for r in rr)
print("residual coefficient ranges:",{m:sorted(set(i for mm,z in coef if m==mm for i in z)) for m in (1,2)})

# Count nontrivial support inequalities after orthant normalization:
# a large coordinate contributes only through terms with nonzero
# coefficient in 2d+(1-r)·|p|+c(r).
orth=np.array(list(it.product((0,1,2,3,4),range(5),range(5),range(5))),np.int16)
rhs=2*orth[:,0,None]+orth[:,1:]@(1-rr).T
mem=np.stack([(rhs+row>=0).all(axis=1) for row in norm])
print("distinct normalized orthant membership patterns:",len(np.unique(np.packbits(mem,axis=1),axis=0)))
print("d thresholds for automatic membership:",Counter(next(d for d in range(5) if z[orth[:,0]>=d].all()) for z in mem))
# Every cover is also an intrinsic cover in its parallel infinite-dihedral
# coset. If M=a·p and e=[g^{-1}a<0], the directional downward count
# |M-e| must increase by exactly one. Check the four mirror-index choices.
for M,e in it.product(range(-30,31),range(2)):
    ks={k for k in range(-65,66) if abs(2*k-M-(1-e))==abs(M-e)+1}
    assert ks<={0,1,M-e,M+1-e} and len(ks)==2
print("cover indices checked: k in {0,1,M-e,M+1-e}; only length-rise-one images are covers")
```
