```python
from itertools import combinations, permutations
from functools import lru_cache, reduce
from fractions import Fraction as F
from collections import Counter
from math import gcd, sqrt, isqrt, lcm
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import qr
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

I = tuple(range(4))
pairs = tuple(combinations(I,2))
corners = [tuple(int(j<=i) for j in I) for i in I]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def prim(v):
    g = reduce(gcd,v)
    return tuple(x//g for x in v)
def norm(v):
    p = prim(v)
    return p if next(i for i in p if i)>0 else tuple(-i for i in p)

def cells(N,mode):
    walls = [tuple(int(j==i)-int(j==i+1) for j in I) for i in range(3)]+[(0,0,0,1)]
    H = set()
    def add(v):
        vals = [dot(v,c) for c in corners]
        if min(vals)<0<max(vals):
            H.add(norm(v))
    for i in I:
        for k in range(1,N):
            add(tuple(N*int(j==i)-k for j in I))
    for i,j in pairs:
        add(tuple(2*int(a in (i,j))-1 for a in I))
        if 'A' in mode:
            for k in range(1,N):
                add(tuple(N*(int(a==i)-int(a==j))-k for a in I))
        if 'M' in mode and i==0:
            for k in range(1,2*N):
                add(tuple(2*N*int(a in (i,j))-k for a in I))
    H = walls+sorted(H)
    @lru_cache(None)
    def mask(v):
        return sum(1<<j for j,h in enumerate(H) if dot(v,h)==0)
    C = [tuple(corners)]
    for j in range(4,len(H)):
        out = []
        prev = (1<<j)-1
        for c in C:
            s = [(v,dot(v,H[j])) for v in c]
            p = [(v,t) for v,t in s if t>0]
            m = [(v,t) for v,t in s if t<0]
            if not p or not m:
                out.append(c)
                continue
            cut = {v for v,t in s if not t}
            for a,x in p:
                for b,y in m:
                    if (mask(a)&mask(b)&prev).bit_count()>=2:
                        cut.add(prim(tuple(x*i-y*j for i,j in zip(b,a))))
            assert len(cut)>=3
            out += [tuple(sorted(cut.union(v for v,t in side))) for side in (p,m)]
        C = out
    return [prim(tuple(map(sum,zip(*c)))) for c in C]

def signature(w,N,mode):
    # Each entry records the S4-orbit of an incident tile; multiplicities matter.
    d = sum(w)
    assert all(w[i]>w[i+1] for i in range(3)) and w[3]>0
    q = [N*x//d for x in w]
    row = [(0,q[i],q[j],int(2*(w[i]+w[j])>d)) for i,j in pairs]
    if 'M' in mode:
        b = [2*N*(w[0]+x)//d for x in w[1:]]
        b = [min(i,2*N-1-i) for i in b]
        row += [(1,*sorted((b[i],b[j]))) for i,j in combinations(range(3),2)]
    if 'A' in mode:
        for i,j,k in combinations(I,3):
            row.append((2,N*(w[i]-w[j])//d,N*(w[j]-w[k])//d,N*(w[i]-w[k])//d))
    return tuple(sorted(row))

def clip(P,a,b,c):
    out = []
    for p,q in zip(P,P[1:]+P[:1]):
        s,t = a*p[0]+b*p[1]-c,a*q[0]+b*q[1]-c
        if s<=0: out.append(p)
        if s*t<0: out.append(tuple(F(s*y-t*x,s-t) for x,y in zip(p,q)))
    return out

@lru_cache(None)
def terms(t,N):
    # Return orbit size, rational coefficient, radicand; single cost / sqrt(2)=a*sqrt(r).
    if t[0]==1:
        _,x,y = t
        return 12*(1+int(x!=y)),F(1,2*N*N),2
    if t[0]==0:
        _,x,y,h = t
        P = [(0,0),(N,0),(0,N)]
        cut = [(-2,-2,-N) if h else (2,2,N)]
        size,scale,r = 6*(1+int(x!=y)),F(4,N*N),1
    else:
        _,x,y,z = t
        P = [(N,0),(-N,N),(0,-N)]
        cut = [(-1,-1,-z),(1,1,z+1)]
        size,scale,r = 24,F(2,3*N*N),6
    for a,b,c in cut+[(-1,0,-x),(1,0,x+1),(0,-1,-y),(0,1,y+1)]:
        P = clip(P,a,b,c)
    A = F(abs(sum(p[0]*q[1]-p[1]*q[0] for p,q in zip(P,P[1:]+P[:1]))),2)
    assert A>0
    return size,A*scale,r

def screen(N,mode):
    W0 = cells(N,mode)
    reps = {signature(w,N,mode):w for w in W0}
    rows,W = list(reps),list(reps.values())
    T = sorted(set(t for row in rows for t in row))
    idx = {t:i for i,t in enumerate(T)}
    B = np.zeros((len(T),len(W)),dtype=np.int32)
    for j,row in enumerate(rows):
        for t in row:
            B[idx[t],j] += 1
    C = [(size*a,r) for size,a,r in (terms(t,N) for t in T)]
    assert sum(a for t,(a,r) in zip(T,C) if t[0]==0 and t[-1]==0)==3
    assert np.all(B[[i for i,t in enumerate(T) if t[0]==0 and t[-1]==0]].sum(axis=0)==3)
    opts = {'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9}
    def solve(cap):
        s = linprog(-np.ones(len(W)),A_ub=B,b_ub=cap,bounds=(0,None),method='highs-ds',options=opts)
        assert s.success,s.message
        return s
    s = solve([float(a)*sqrt(r) for a,r in C])
    print(N,mode,'chamber cells, distinct signatures, tile orbits:',len(W0),len(W),len(T),
          'normalized LP:',-s.fun,flush=True)
    if -s.fun<1-1e-8:
        return
    for den in (16,256,65536):
        caps = [a*F(isqrt(r*den*den),den) for a,r in C]
        b = np.array([float(c) for c in caps])
        s = solve(b)
        if -s.fun<1-1e-8: continue
        J = np.where(s.x>1e-11)[0]
        A = B[:,J]
        tight = np.where(np.abs(A@s.x[J]-b)<1e-9)[0]
        def good(m):
            return min(m)>=0 and sum(m)==1 and all(
                sum(int(row[j])*m[j] for j in np.flatnonzero(row))<=cap for row,cap in zip(A,caps))
        for lim in (4096,1000000):
            masses = [F(float(x)).limit_denominator(lim) for x in s.x[J]]
            if good(masses): break
        else:
            _,R,p = qr(A[tight].T.astype(float),mode='economic',pivoting=True)
            if len(p)<len(J) or abs(R[len(J)-1,len(J)-1])<1e-8: continue
            ixs = tight[p[:len(J)]]
            d = lcm(*(caps[i].denominator for i in ixs))
            M = DomainMatrix.from_Matrix(Matrix(A[ixs].tolist()))
            v = DomainMatrix.from_Matrix(Matrix([int(caps[i]*d) for i in ixs]))
            num,div = M.solve_den(v)
            masses = [F(int(x),d*int(div)) for x in num.to_Matrix()]
            if not good(masses): continue
        print('exact verified orbit masses:',[(W[j],str(m)) for j,m in zip(J,masses) if m],flush=True)
        return
    print('rational reconstruction failed',flush=True)

for mode in ('EM','EA','EMA'):
    screen(8,mode)
```
