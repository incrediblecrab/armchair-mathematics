```python
from itertools import accumulate, permutations, product
from collections import Counter
from fractions import Fraction
from math import comb, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix, ZZ
from sympy.polys.matrices import DomainMatrix

# Regenerate and consume the base cases in this run; no cross-run files.
def partitions(blocks):
    for gaps in product(range(1,5), repeat=len(blocks)-1):
        yield tuple(sum(gaps[i:]) for i,b in enumerate(blocks) for _ in range(b))

def hives(l,m,v,cap=None):
    n = len(l)
    L, V = (0,*accumulate(l)), (0,*accumulate(v))
    assert L[n]+sum(m) == V[n]
    H = [None]*(n+1)
    H[n] = tuple(L[n]+x for x in (0,*accumulate(m)))
    out = []
    def layer(r):
        b = H[r+1]
        s = [b[i+1]-b[i] for i in range(r+1)]
        lo, hi = [], []
        for k in range(r+1):
            a = max(b[k]-l[r-k], b[k+1]-v[k])
            z = min(b[k]-l[r], b[k+1]-v[r])
            if r+2 <= n:
                z = min(z,b[k]+b[k+1]-H[r+2][k+1])
            if k == 0:
                a,z = max(a,L[r]),min(z,L[r])
            if k == r:
                a,z = max(a,V[r]),min(z,V[r])
            if a > z:
                return
            lo.append(a)
            hi.append(z)
        for k in range(r-1,-1,-1):
            lo[k] = max(lo[k],lo[k+1]-s[k])
            hi[k] = min(hi[k],hi[k+1]-s[k+1])
            if lo[k] > hi[k]:
                return
        if not r:
            H[0] = (0,)
            out.append(tuple(H))
            return
        row = [L[r]]+[0]*r
        def fill(i):
            if i > r:
                H[r] = tuple(row)
                layer(r-1)
                return
            for z in range(max(lo[i],row[i-1]+s[i]),min(hi[i],row[i-1]+s[i-1])+1):
                row[i] = z
                fill(i+1)
                if cap is not None and len(out) >= cap:
                    return
        fill(1)
    layer(n-1)
    return out

def tableau(h,l,m,v):
    # Independently check the skew shape, content, columns and lattice reading word.
    n = len(l)
    used = [0]*n
    rows = []
    for r in range(1,n+1):
        row = []
        for k in range(1,r+1):
            count = h[r][k]-h[r][k-1]-(h[r-1][k]-h[r-1][k-1] if k<r else 0)
            assert count >= 0
            row.extend([k]*count)
        assert len(row) == v[r-1]-l[r-1]
        if rows:
            for j,x in enumerate(row,l[r-1]+1):
                if j > l[r-2]:
                    assert rows[-1][j-l[r-2]-1] < x
        for x in reversed(row):
            used[x-1] += 1
            if x>1:
                assert used[x-2] >= used[x-1]
        rows.append(row)
    assert tuple(used) == m
    return "/".join("".join(map(str,row)) or "-" for row in rows)

def idx(r,k):
    return r*(r+1)//2+k

I = [idx(r,k) for r in range(1,9) for k in range(1,r)]
R = []
def rh(a,b,c,d):
    row = np.zeros(55,dtype=np.int64)
    for p,sgn in ((a,1),(b,1),(c,-1),(d,-1)):
        row[idx(*p)] += sgn
    R.append(row)

for r in range(1,9):
    for k in range(1,r+1):
        rh((r+1,k),(r,k-1),(r+1,k-1),(r,k))
        rh((r,k),(r+1,k),(r,k-1),(r+1,k+1))
for r in range(8):
    for k in range(r+1):
        rh((r+1,k),(r+1,k+1),(r,k),(r+2,k+1))
R = np.array(R)
A = R[:,I]
assert A.shape == (108,28)

def integral_ray(xs):
    fs = [Fraction(float(x)).limit_denominator(10**6) for x in xs]
    q = lcm(*(x.denominator for x in fs))
    return np.array([x.numerator*(q//x.denominator) for x in fs],dtype=object)

def certify(tight):
    # B d >= 0 is the tangent cone at the centroid of the three base hives.
    B = A[list(tight)]
    t,m = B.shape
    lp = linprog(np.r_[np.zeros(m),-np.ones(t)],
                 A_ub=np.column_stack((-B,np.eye(t))),b_ub=np.zeros(t),
                 bounds=[(None,None)]*m+[(0,1)]*t,method="highs-ds")
    assert lp.success, lp.message
    d,y = integral_ray(lp.x[:m]),integral_ray(-lp.ineqlin.marginals)
    slack = B@d
    # Only the following integer tests and the rank over Q determine the result.
    assert min(y)>=0 and min(slack)>=0 and all(B.T@y == 0)
    assert all((u>0) != (v>0) for u,v in zip(y,slack))
    # Positive entries of y force global equalities; a small step along d
    # makes every remaining inequality strict, proving the upper bound sharp.
    F = B[np.array([u>0 for u in y],dtype=bool)]
    rank = DomainMatrix.from_list(F.tolist(),ZZ).rank() if len(F) else 0
    return 28-rank,d,y,F

def cubic_witness(X,d,F):
    step = np.zeros(55,dtype=object)
    step[I] = d
    D = 1+3*int(max(abs(R@step)))
    Y = D*X.astype(object).sum(axis=0)+3*step  # interior relative to its hull
    assert min(R@Y) >= 0
    ker = Matrix(len(F),28,F.flatten().tolist()).nullspace()
    dirs = []
    for b in ker[:3]:
        den = lcm(*(int(x.q) for x in b))
        a = np.zeros(55,dtype=object)
        a[I] = [int(x*den) for x in b]
        dirs.append(a)
    assert len(dirs)==3
    E = 1+max(int(max(abs(R@a))) for a in dirs)
    q = 3*D*E
    points = [E*Y]+[E*Y+a for a in dirs]
    boundary = sorted(set(range(55))-set(I))
    for p in points:
        assert min(R@p)>=0 and all(p[boundary]==q*X[0,boundary].astype(object))
    assert Matrix([(p-points[0])[I].tolist() for p in points[1:]]).rank()==3
    k = 3*(q+2)**2+1
    assert comb(k+3,3)>comb(k*q+2,2)
    return q,[p[I].tolist() for p in points],k,comb(k+3,3),comb(k*q+2,2)

start = monotonic()
patterns,examples = {},{}
base,classes,supported = Counter(),Counter(),Counter()
have_cubic = False
ls = list(partitions((3,3,3)))
for mb in sorted(set(permutations((4,3,2)))):
    for vb in sorted(set(permutations((3,2,2,2)))):
        vs = [(v,sum(v)) for v in partitions(vb)]
        for l,m in product(ls,partitions(mb)):
            size = sum(l)+sum(m)
            up = tuple(min(l[i]+m[j-i] for i in range(j+1)) for j in range(9))
            low = tuple(max(l[i]+m[j+8-i] for i in range(j,9)) for j in range(9))
            for v0,sv in vs:
                b,rem = divmod(size-sv,9)
                if rem or b<0:
                    continue
                v = tuple(x+b for x in v0)
                if any(not a<=x<=z for a,x,z in zip(low,v,up)):
                    base[0] += 1
                    continue
                hs = hives(l,m,v,4)
                base[len(hs)] += 1
                if len(hs)!=3:
                    continue
                tabs = [tableau(h,l,m,v) for h in hs]
                assert len(set(tabs))==3
                X = np.array([sum(h,()) for h in hs],dtype=np.int64)
                S = X@R.T
                assert S.min()>=0
                tight = tuple(map(int,np.flatnonzero(S.sum(axis=0)==0)))
                if tight not in patterns:
                    patterns[tight] = certify(tight)
                dim,d,y,F = patterns[tight]
                u,w = (X[1:]-X[0])[:,I]
                bd = 1+int((u@u)*(w@w)>(u@w)**2)
                assert bd<=dim
                if dim>=3 and not have_cubic:
                    print("CUBIC CERTIFICATE: partitions, exhaustive base tableaux, dimension:",
                          l,m,v,tabs,dim,flush=True)
                    print("q, four integral interiors (r increasing, k=1..r-1), k, lower bound, quadratic:",
                          cubic_witness(X,d,F),flush=True)
                    have_cubic = True

                l2,m2,v2 = (tuple(2*x for x in p) for p in (l,m,v))
                hs2 = hives(l2,m2,v2)
                tabs2 = [tableau(h,l2,m2,v2) for h in hs2]
                c2 = len(tabs2)
                assert len(set(tabs2))==c2
                key = (bd,dim,c2)
                classes[key] += 1
                if bd==dim==2:
                    # In the certified plane, is every edge a supporting rhombus?
                    ok = all(np.any((S[i]>0)&(S[(i+1)%3]==0)&(S[(i+2)%3]==0))
                             for i in range(3))
                    supported[bd,bool(ok)] += 1
                elif bd==dim==1:
                    a,_,c = sorted(range(3),key=lambda j:tuple(X[j]))
                    ok = np.any((S[a]==0)&(S[c]>0)) and np.any((S[c]==0)&(S[a]>0))
                    supported[bd,bool(ok)] += 1
                ex = (size,l,m,v,tabs,tabs2)
                if key not in examples or ex[:4]<examples[key][:4]:
                    examples[key] = ex
    print("Completed mu order",mb,"base-three cases",sum(classes.values()),
          "elapsed",round(monotonic()-start,1),flush=True)

assert base==Counter({0:24771,1:5954,2:2522,3:2342,4:1494})
print("Base counts (4 means >=4):",sorted(base.items()))
print("Distinct exactly certified tangent cones:",len(patterns))
print("(base affine dimension, rational hive dimension, exact C(2)):",
      sorted(classes.items()))
print("(dimension, each hull facet explicitly rhombus-supported):",sorted(supported.items()))
for key,ex in sorted(examples.items()):
    print("Smallest example for",key,"(|nu|, lambda, mu, nu, base tableaux, doubled tableaux):",ex)
```
