```python
from itertools import combinations, permutations
from functools import lru_cache, reduce
from fractions import Fraction as F
from collections import Counter
from math import gcd, sqrt, isqrt
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

I = tuple(range(4))
pairs = list(combinations(I, 2))
perms = list(permutations(I))
e = [tuple(int(i == j) for j in I) for i in I]
corners = [tuple(int(j <= i) for j in I) for i in I]

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

def primitive(v):
    g = reduce(gcd,v)
    return tuple(x//g for x in v)

def normal(v):
    v = primitive(v)
    return v if next(x for x in v if x) > 0 else tuple(-x for x in v)

def samples(mode):
    # Homogeneous barycentric coordinates. First partition the ordered chamber;
    # all 24 permutations will be used in both the dual and the binary test.
    walls = [normal(tuple(e[i][j]-e[i+1][j] for j in I)) for i in range(3)] + [e[3]]
    H = set()
    for i in I:
        for k in (1,2,3):
            H.add(normal(tuple(4*t-k for t in e[i])))
    for i,j in pairs:
        H.add(normal(tuple(2*(e[i][a]+e[j][a])-1 for a in I)))
        if 'A' in mode:
            for k in range(-3,4):
                H.add(normal(tuple(4*(e[i][a]-e[j][a])-k for a in I)))
    if 'M' in mode:
        for i in (1,2,3):
            for k in range(1,8):
                H.add(normal(tuple(8*(e[0][a]+e[i][a])-k for a in I)))
    H = walls + sorted(h for h in H if min(dot(h,v) for v in corners)<0<max(dot(h,v) for v in corners))
    @lru_cache(None)
    def mask(v):
        return sum(1<<j for j,h in enumerate(H) if dot(h,v)==0)
    cells = [tuple(corners)]
    for j in range(4,len(H)):
        out = []
        prev = (1<<j)-1
        for cell in cells:
            s = {v:dot(H[j],v) for v in cell}
            pos = [v for v in cell if s[v]>0]
            neg = [v for v in cell if s[v]<0]
            if not pos or not neg:
                out.append(cell)
                continue
            cut = {v for v in cell if s[v]==0}
            for p in pos:
                for n in neg:
                    if (mask(n)&mask(p)&prev).bit_count() >= 2:
                        cut.add(primitive(tuple(s[p]*a-s[n]*b for a,b in zip(n,p))))
            assert len(cut)>=3
            out.extend(tuple(sorted(cut.union(side))) for side in (pos,neg))
        cells = out
    return [tuple(map(sum,zip(*cell))) for cell in cells]

def tiles(w,mode):
    d = sum(w)
    row = [(0,i,j,4*w[i]//d,4*w[j]//d,int(2*(w[i]+w[j])>d)) for i,j in pairs]
    if 'M' in mode:
        # x_i = 2*(lambda_0+lambda_i)-1; actual Cartesian spacing is 1/4.
        bins = [8*(w[0]+w[i])//d for i in (1,2,3)]
        row += [(1,i,*[bins[j-1] for j in (1,2,3) if j!=i]) for i in (1,2,3)]
    if 'A' in mode:
        for i in I:
            a,b,c = [j for j in I if j!=i]
            q,r = 4*(w[a]-w[b]),4*(w[b]-w[c])
            row.append((2,i,q//d,r//d,(q+r)//d))
    return tuple(row)

def clip(P,a,b,c):
    out = []
    for p,q in zip(P,P[1:]+P[:1]):
        s,t = a*p[0]+b*p[1]-c,a*q[0]+b*q[1]-c
        if s<=0:
            out.append(p)
        if s*t<0:
            out.append(tuple(F(s*y-t*x,s-t) for x,y in zip(p,q)))
    return out

@lru_cache(None)
def cost(T):
    # Cost divided by sqrt(2), represented exactly as coefficient * sqrt(radicand).
    if T[0]==1:
        return F(1,32),2
    if T[0]==0:
        _,i,j,x,y,h = T
        P = [(0,0),(4,0),(0,4)]
        cuts = [(-1,-1,-2) if h else (1,1,2)]
        scale,rad = F(1,4),1
    else:
        _,i,x,y,z = T
        P = [(4,0),(-4,4),(0,-4)]
        cuts = [(-1,-1,-z),(1,1,z+1)]
        scale,rad = F(1,24),6
    for a,b,c in cuts+[(-1,0,-x),(1,0,x+1),(0,-1,-y),(0,1,y+1)]:
        P = clip(P,a,b,c)
    area = F(abs(sum(p[0]*q[1]-p[1]*q[0] for p,q in zip(P,P[1:]+P[:1]))),2)
    assert area>0
    return area*scale,rad

def search(mode):
    W = samples(mode)
    rows, orbits = set(),[]
    for w in W:
        ct = Counter()
        for p in perms:
            r = tiles(tuple(w[j] for j in p),mode)
            ct.update(r)
            rows.add(r)
        orbits.append(ct)
    rows = sorted(rows)
    T = sorted(set(t for row in rows for t in row))
    idx = {t:j for j,t in enumerate(T)}
    def sparse(entries,shape):
        v = list(entries)
        i,j,x = zip(*v)
        return coo_matrix((x,(i,j)),shape=shape).tocsr()
    R = sparse(((i,idx[t],1) for i,row in enumerate(rows) for t in row),(len(rows),len(T)))
    D = sparse(((idx[t],i,n/24) for i,ct in enumerate(orbits) for t,n in ct.items()),(len(T),len(W)))
    C = [cost(t) for t in T]
    f = np.array([float(a)*sqrt(r) for a,r in C])
    opposite = [t for t in T if t[0]==0 and t[1:3] in ((0,1),(2,3)) and t[-1]==0]
    assert sum(cost(t)[0] for t in opposite)==1 and all(set(opposite).intersection(row) for row in rows)
    print(mode,'chamber cells, distinct constraints, tiles:',len(W),len(rows),len(T),flush=True)
    opts = {'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9}
    def dual(f):
        ans = linprog(-np.ones(len(W)),A_ub=D,b_ub=f,bounds=(0,None),method='highs-ds',options=opts)
        assert ans.success,ans.message
        return ans
    lp = dual(f)
    print('fractional optimum / sqrt(2):',-lp.fun,flush=True)
    if -lp.fun >= 1-1e-8:
        for den in (64,256,1024,4096,65536):
            cap = [a if r==1 else F(isqrt((a.numerator**2*r*den**2)//a.denominator**2),den) for a,r in C]
            s = dual(np.array(list(map(float,cap))))
            if -s.fun<1-1e-8:
                continue
            for lim in (1000,100000,10000000):
                mass = [F(float(x)).limit_denominator(lim) for x in s.x]
                if min(mass)<0 or sum(mass)!=1:
                    continue
                load = Counter()
                for y,ct in zip(mass,orbits):
                    if y:
                        for t,n in ct.items():
                            load[t] += y*n/24
                if all(load[t]<=b for t,b in zip(T,cap)):
                    cert = [(primitive(w),str(y)) for w,y in zip(W,mass) if y]
                    print('EXACT dual: orbit masses',cert,flush=True)
                    return
        print('exact dual reconstruction unsuccessful',flush=True)
    else:
        s = milp(f,integrality=np.ones(len(T)),bounds=Bounds(0,1),
                 constraints=LinearConstraint(R,1,np.inf),options={'time_limit':40,'mip_rel_gap':0})
        print('unsymmetrized MILP',s.message,'incumbent',s.fun,'bound',getattr(s,'mip_dual_bound',None),flush=True)
        if s.x is not None and s.fun<1-1e-8:
            take = {t for t,x in zip(T,s.x) if x>0.5}
            assert all(take.intersection(row) for row in rows)
            print('candidate tiles:',sorted(take),'exact normalized cost:',
                  {r:sum(a for t in take for a,b in [cost(t)] if b==r) for r in (1,2,6)},flush=True)

for mode in ('EM','EA','EMA'):
    search(mode)
```
