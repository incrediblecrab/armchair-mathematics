```python
from itertools import product, combinations
from functools import reduce
from fractions import Fraction
from math import gcd, lcm, comb
import numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import linprog

def rot(w,k):
    return ((w<<k)|(w>>(7-k))) & 127
def rev(w):
    return sum(((w>>i)&1)<<(-i%7) for i in range(7))
def br(w):
    return min(rot(v,k) for v in (w,rev(w)) for k in range(7))
def word(w):
    return tuple((w>>i)&1 for i in range(7))
B=sorted({br(w) for w in range(128)})
opt=sorted(set(B)-{0,11,127})
masks=[2815,3839,6911,11007,32511,32767]
def support(mask):
    return {0,11,127}|{v for i,v in enumerate(opt) if mask>>i&1}
common=set.intersection(*(support(i) for i in masks))
# Every achiral necklace in the common support has a column containing
# zero, regardless of its length. Use only these words for a lower bound.
V=np.array([word(w) for w in range(128) if br(w) in common and
            rev(w) in {rot(w,i) for i in range(7)}],dtype=np.int64)
print("common horizontal core: #words, bracelets",len(V),sorted(common-{11}),flush=True)

def proposal(V):
    rows=set()
    for eq in np.unique(np.round(ConvexHull(V).equations,10),axis=0):
        eq=eq/max(abs(eq[:-1]))
        f=[Fraction(float(x)).limit_denominator(1000) for x in eq]
        d=lcm(*(x.denominator for x in f))
        a=np.array([int(x*d) for x in f])
        # Only use inequalities whose validity has been verified exactly.
        assert (V@a[:-1]+a[-1]).max()==0
        rows.add(tuple(a))
    return np.array(sorted(rows))
F=proposal(V)
W=np.r_[np.c_[V,np.ones(len(V),dtype=int)],[[1]*7+[2]]].T
# The last column is an interior point at degree two: the diagonal
# midpoint is interior since 0, 1, and all e_i belong to the core.
def certify(x,m,strict):
    target=np.array(list(x)+[m])
    obj=np.zeros(W.shape[1]); obj[-1]=-1
    sol=linprog(obj,A_eq=W,b_eq=target,bounds=(0,None),method="highs")
    assert sol.success
    f=[Fraction(float(y)).limit_denominator(10000) for y in sol.x]
    d=lcm(*(y.denominator for y in f))
    a=np.array([int(y*d) for y in f])
    assert min(a)>=0 and (not strict or a[-1]>0)
    assert (W@a==d*target).all()

def core_count(m,strict):
    if m==0: return int(not strict)
    axis=range(int(strict),m+1-int(strict))
    X=np.array(list(product(axis,repeat=7)),dtype=np.int64).reshape(-1,7)
    if not len(X): return 0
    ok=np.ones(len(X),dtype=bool)
    for a in F:
        ok &= X@a[:-1]+m*a[-1] <= -int(strict)
    # Valid inequalities exclude all other candidates. Certify the
    # surviving points by exact barycentric coordinates, one per orbit.
    seen=set()
    for row in X[ok]:
        x=tuple(map(int,row))
        if x in seen: continue
        certify(x,m,strict)
        for v in (x,x[::-1]):
            seen.update(v[i:]+v[:i] for i in range(7))
    assert len(seen)==sum(ok)
    return len(seen)

C=[core_count(m,False) for m in range(4)]
I=[core_count(m,True) for m in range(5)]
def conv(a,b):
    return list(map(int,np.convolve(a,b)))
den=[(-1)**j*comb(8,j) for j in range(9)]
hq=conv(C,den)[:4]+conv(I,den)[4:0:-1]
# The two unit-height pyramids over Q with apices (0,+/-1) meet at Q.
# All P in the signed-column test contain this full-dimensional subpolytope.
lower=np.array(conv(hq,[1,1]))
print("Q closed 0..3, interior 0..4, h*, double pyramid h* lower bound",
      C,I,hq,lower.tolist(),flush=True)

def prim(v):
    g=gcd(*map(int,v))
    return tuple(int(x)//g for x in v)
planes={prim(v) for v in product(range(-2,3),repeat=3) if any(v)}
planes=sorted({max(v,tuple(-x for x in v)) for v in planes})
rays=set()
for v,w in combinations(planes,2):
    n=prim(np.cross(v,w))
    rays.update((n,tuple(-x for x in n)))
rays=np.array(sorted(rays))
def reflect(mask):
    words=[word(w) for w in range(128) if br(w) in support(mask)]
    # At x0=c the doubled coordinates are the pair sums. For prescribed
    # x0, the other three coordinates belong to the Minkowski interpolation
    # of the two side polytopes. Their support functions are linear on
    # each normal-order cone, hence it suffices to check its extreme rays.
    Y=[np.array([[v[i]+v[-i] for i in (1,2,3)] for v in words if v[0]==c])
       for c in (0,1)]
    b0,b1=[(rays@y.T).max(axis=1) for y in Y]
    F=np.c_[b0-b1,2*rays,-b0]
    ns=[]
    for m in range(10):
        X=np.array(list(product(range(m+1),repeat=4)),dtype=np.int64)
        ok=np.ones(len(X),dtype=bool)
        for a in F:
            ok &= (X@a[:-1]+m*a[-1]<=0)
        ns.append(int(ok.sum()))
    sd=conv([1,-1],[(-1)**(j//2)*comb(4,j//2) if j%2==0 else 0 for j in range(9)])
    s=conv(ns,sd)[:10]
    # The Ehrhart denominator divides (1-t^2)^5. Thus (1+t)*phi_s
    # has degree at most nine; zero degree-nine trace proves termination.
    assert s[9]==0
    return ns,np.array(s[:9])

R=np.array([1]+[4]*6+[3,0])
for mask in masks:
    ns,S=reflect(mask)
    print("mask",mask,"reflection counts 0..9",ns,"S",S.tolist())
    print("H=1 lower numerator D+6R-7|S| (covers both 1D types):",
          (lower+6*R-7*abs(S)).tolist(),flush=True)
```
