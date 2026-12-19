```python
import itertools as it
import math
from collections import Counter
from fractions import Fraction as F
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

E = sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
P = list(map(int,"432434111134112233132212414344"))
pent = [3,27,24,26,4]
C = [next(iter(set(E[pent[i-1]]) & set(E[pent[i]]))) for i in range(5)]
pos = [sum(9-2*P[e] for e in pent[:i]) for i in range(5)]
sides = [[2,3,4,23,24,26,27], sorted(set(range(30))-{2,23})]
R = np.array([m for m in range(512) if not m & (((m<<1)&511)|(m>>8))])
def bit(m,i): return (m>>i)&1
def pat(m,places): return sum(bit(m,i)<<j for j,i in enumerate(places))
def act(m,s,t): return sum(int(bit(m,i))<<((s*i+t)%9) for i in range(9))
def terminal(d):
    es=sides[d]
    vs=sorted(set(it.chain.from_iterable(E[e] for e in es)))
    m=np.arange(4096)
    ok=(m & ~sum(1<<v for v in vs))==0
    for e in es:
        u,v=E[e]
        if P[e]==4: ok &= (bit(m,u)*bit(m,v)==0)
    return m[ok],vs
data=[terminal(d) for d in range(2)]

def rational(x,n):
    return [F(float(t)).limit_denominator(n) for t in x]

def scaled(q):
    den=math.lcm(1,*(v.denominator for v in q))
    return np.array([int(v*den) for v in q],dtype=object),den

def pair(ds,twist=(1,0),sym=False,empty_max=False,show=False):
    sizes=[len(R)]+[len(data[d][0]) for d in ds]+[1]
    starts=np.cumsum([0]+sizes); n=int(starts[-1])
    def row(*terms):
        a=np.zeros(n,dtype=int)
        for j,v in terms: a[starts[j]:starts[j+1]]+=v
        return a
    eq=[]; b=[]; ub=[]; h=[]
    def equal(a,v): eq.append(a); b.append(v)
    def upper(a,v): ub.append(a); h.append(v)
    T=len(sizes)-1
    equal(row((0,1),(T,-1)),0)
    for i in range(9): equal(row((0,bit(R,i))),1)
    if sym:
        for r in R:
            rep=min(act(r,s,t) for s in (-1,1) for t in range(9))
            if r!=rep: equal(row((0,(R==r).astype(int)-(R==rep).astype(int))),0)
    if empty_max:
        equal(row((0,np.array([int(int(r).bit_count() not in (0,4)) for r in R]))),0)
    for j,d in enumerate(ds,1):
        m,vs=data[d]
        equal(row((j,1),(T,-1)),0)
        for v in vs: equal(row((j,bit(m,v))),1)
        for e in sides[d]:
            p=P[e]; u,v=E[e]
            joint=bit(m,u)*bit(m,v)
            # Even 2p and odd 9-2p paths, with singleton marginal 1.
            upper(row((j,-joint),(T,-p)),-(1+2*p))
            if p<4: upper(row((j,joint),(T,p-4)),-2*(4-p))
        s,t=(1,0) if j==1 else twist
        places=[(s*i+t)%9 for i in pos]
        for a in range(32):
            equal(row((0,(pat(R,places)==a).astype(int)),
                      (j,-(pat(m,C)==a).astype(int))),0)
    A=np.array(eq,dtype=int); B=np.array(ub,dtype=int)
    b=np.array(b,dtype=int); h=np.array(h,dtype=int)
    c=row((T,1))
    z=linprog(c,A_eq=csr_matrix(A),b_eq=b,A_ub=csr_matrix(B),b_ub=h,
              bounds=(0,None),method="highs-ds")
    if not z.success: return ("solver",z.status)
    ix=np.flatnonzero(z.x>1e-10)
    for cap in (1000,10**5,10**7):
        x=rational(z.x[ix],cap); w,D=scaled(x)
        if (all(w>=0) and all(A[:,ix]@w==D*b.astype(object))
                and all(B[:,ix]@w<=D*h.astype(object))): break
    else: return ("unverified primal",z.fun)
    primal=F(int(c[ix]@w),D)
    for cap in (1000,10**5,10**7):
        dual=rational(np.r_[z.eqlin.marginals,z.ineqlin.marginals],cap)
        yz,D=scaled(dual); y,g=yz[:len(b)],yz[len(b):]
        if (all(g<=0) and all(A.T@y+B.T@g<=D*c.astype(object))
                and F(int(b@y+h@g),D)==primal): break
    else: return ("unverified dual",str(primal))
    if show:
        tab=dict(zip(ix,x))
        print("invariant optimum per-trace masses, singleton marginal 1:",
              [(int(r),str(tab[i])) for i,r in enumerate(R) if i in tab and
               r==min(act(r,s,t) for s in (-1,1) for t in range(9))],flush=True)
    return str(primal)

print("common invariant law optimum:",pair([0,1],sym=True,show=True),flush=True)
print("empty plus nine maximum traces, invariant optimum:",
      pair([0,1],sym=True,empty_max=True,show=True),flush=True)
for ds in ([0,0],[0,1],[1,1]):
    for s in (1,-1):
        out=[pair(ds,(s,t)) for t in range(9)]
        print("disk sides, sign, exact optima at shifts 0..8:",ds,s,out,flush=True)
```
