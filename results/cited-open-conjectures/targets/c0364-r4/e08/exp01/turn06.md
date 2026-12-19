```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
import time
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

# For the same Pieri screen, try to remove the width cutoff on its 33
# surviving row profiles. Certify lattice vertices for arbitrary integral
# boundary values, not just for the 14742 enumerated boundaries.
profiles = {
    11:{31:574,45:397,79:504,124:84}, 13:{31:574,45:266,46:504,79:882,124:336},
    14:{31:630,45:397,46:266,79:882,124:336},
    15:{29:574,30:882,60:714,77:882,78:1386,92:336,108:714},
    19:{29:182,30:184},25:{77:252,78:252},26:{44:70},27:{15:504},
    28:{29:138,60:184},30:{28:184},49:{31:168},56:{79:210},57:{15:294}
}
n=8
points=[(i,j) for i in range(9) for j in range(9-i)]
idx={p:k for k,p in enumerate(points)}
ins=[k for k,(i,j) in enumerate(points) if i*j and i+j<8]
bdy=[k for k in range(45) if k not in ins]
edge=defaultdict(list)
def tile(a,b,c):
    for u,v,w in [(a,b,c),(b,c,a),(c,a,b)]:
        edge[tuple(sorted((u,v)))].append(w)
for i,j in points:
    if i+j<8: tile((i,j),(i+1,j),(i,j+1))
    if i+j<7: tile((i+1,j),(i,j+1),(i+1,j+1))
D=[]
for (u,v),ends in sorted(edge.items()):
    if len(ends)==2:
        x=np.zeros(45,dtype=np.int64)
        for p in (u,v): x[idx[p]]+=1
        for p in ends: x[idx[p]]-=1
        D.append(x)
D=np.array(D)
sides=[[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,i) for i in range(9)]]
def eqrows(prof):
    E=[]
    for mask,side in zip(prof,sides):
        for i in range(7):
            if not (mask>>i)&1:
                x=np.zeros(45,dtype=np.int64)
                for j,v in enumerate((1,-2,1)): x[idx[side[i+j]]]=v
                E.append(x)
    return np.array(E)

def tight(E):
    a,b=len(D),len(E)
    eq=np.column_stack([D.T,-E.T,np.zeros((45,a))])
    ub=np.column_stack([-np.eye(a),np.zeros((a,b)),np.eye(a)])
    sol=linprog(np.r_[np.zeros(a+b),-np.ones(a)],A_eq=eq,b_eq=np.zeros(45),
                A_ub=ub,b_ub=np.zeros(a),bounds=[(0,None)]*a+[(None,None)]*b+[(0,1)]*a,
                method="highs")
    assert sol.success
    v=[Fraction(float(x)).limit_denominator(100000) for x in sol.x[:a+b]]
    scale=lcm(*(x.denominator for x in v))
    v=np.array([int(x*scale) for x in v],dtype=object)
    w,y=v[:a],v[a:]
    assert min(w)>=0 and all(w@D==y@E)
    return tuple(i for i in range(a) if w[i]>0)

def int_kernel(F):
    V=Matrix(F.tolist()).nullspace()
    cols=[]
    for v in V:
        m=lcm(*(int(x.q) for x in v))
        cols.append([int(x*m) for x in v])
    return np.array(cols,dtype=np.int64).T

def sums(p):
    s=[0]
    for v in p: s += [z+v for z in s]
    return s
H={1:[]}
for m in range(2,9):
    h=[]
    for k in range(1,m):
        S=[]
        for I in combinations(range(m),k):
            p=tuple(I[j]-j for j in reversed(range(k)))
            S.append((sum(1<<i for i in I),sum(p),sums(p)))
        by=defaultdict(list)
        for K,d,z in S: by[d].append((K,z))
        for I,a,x in S:
            for J,b,y in S:
                for K,z in by[a+b]:
                    if all(z[w]<=x[u]+y[v] for u,v,w in H[k]): h.append((I,J,K))
    H[m]=h
I,J,K=np.array(H[8]).T

def classify(prof):
    E=eqrows(prof)
    Z=tight(E)
    U=int_kernel(D[np.ix_(Z,ins)])
    assert U.shape==(21,2)
    G=D[:,ins]@U
    det=G[:,0,None]*G[None,:,1]-G[:,1,None]*G[None,:,0]
    stats=Counter()
    bad=[]
    @lru_cache(None)
    def face(F):
        # If every internal coordinate functional is an integer linear
        # combination of the boundary ones on this face, every vertex on
        # it with integral boundary is integral. HNF compares row lattices.
        W=int_kernel(np.vstack([E,D[list(F)]]))
        lhs=Matrix(W[bdy].T.tolist())
        if hermite_normal_form(lhs)==hermite_normal_form(Matrix(W.T.tolist())):
            return "boundary lattice"
        ss=[]
        for side in sides:
            B=W[[idx[p] for p in side]]
            V=np.diff(B,axis=0)
            s=np.zeros((256,W.shape[1]),dtype=np.int64)
            for i,v in enumerate(V):
                s[1<<i:2<<i]=s[:1<<i]+v
            ss.append(s)
        # A forced Horn equality excludes this vertex from every strictly
        # Horn-interior boundary, including coarsenings of the gap profile.
        if np.any(np.all(ss[0][I]+ss[1][J]==ss[2][K],axis=1)):
            return "proper Horn wall"
        return "unresolved"
    for i,j in combinations(range(84),2):
        v=abs(int(det[i,j]))
        if v==0: continue
        if v==1:
            stats["unit determinant"]+=1
            continue
        F=tight(np.vstack([E,D[[i,j]]]))
        assert i in F and j in F
        g=0
        for u,w in combinations(F,2):
            g=gcd(g,int(det[u,w]))
            if g==1: break
        if g==1:
            stats["unit determinant ideal after closure"]+=1
        else:
            c=face(F)
            stats[c]+=1
            if c=="unresolved": bad.append((i,j,v,g))
    return stats,bad

start=time.monotonic()
closed=Counter()
pairs=Counter()
remaining=[]
for mm,tab in profiles.items():
    for mn,mult in tab.items():
        p=(12,mm,mn)
        s,bad=classify(p)
        print("profile",p,"vertex-pair classifications",dict(s),
              "first unresolved",bad[:2],flush=True)
        pairs.update(s)
        if bad: remaining.append((p,mult,len(bad)))
        else:
            closed["profiles"]+=1
            closed["width-eight cases on these profiles"]+=mult
        if time.monotonic()-start>235: break
    if time.monotonic()-start>235: break
print("closed for arbitrary widths and all scales, conditional only on the indicated repeated slopes,"
      " strict Horn inequalities and H(1)=3:",dict(closed))
print("total vertex pairs",dict(pairs),"unresolved tested profiles",remaining,
      "seconds",round(time.monotonic()-start,1))
```
