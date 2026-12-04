```python
# At the two tight ratios below 7/3, distinguish actual simultaneous
# conflicts from configurations already blocked by one attachment.
import itertools as it
import math
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

E = sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
P = list(map(int, "432434111134112233132212414344"))
H = list(map(int, "332111344344331323434123411142"))
sides = [[2,3,4,23,24,26,27], sorted(set(range(30))-{2,23})]
faces = [tuple(E.index(e) for e in it.combinations(v,2))
         for v in it.combinations(range(12),3) if all(e in E for e in it.combinations(v,2))]
R = np.array([m for m in range(512) if not m & (((m<<1)&511)|(m>>8))])
def bit(m,i): return (m>>i)&1
def pat(m,places): return sum(bit(m,i)<<j for j,i in enumerate(places))
def masks(es,p):
    vs=sorted(set(it.chain.from_iterable(E[e] for e in es)))
    m=np.arange(4096)
    ok=(m & ~sum(1<<v for v in vs))==0
    for e in es:
        u,v=E[e]
        if p[e]==4: ok &= (bit(m,u)*bit(m,v)==0)
    return m[ok],vs

def ints(a,cap):
    q=[F(float(v)).limit_denominator(cap) for v in a]
    den=math.lcm(1,*(v.denominator for v in q))
    return np.array([int(v*den) for v in q],dtype=object),den

class LP:
    def __init__(self,widths):
        self.st=np.cumsum([0]+widths); self.n=int(self.st[-1])
        self.eq=[]; self.b=[]; self.ub=[]; self.h=[]
    def row(self,*terms):
        a=np.zeros(self.n,dtype=int)
        for j,v in terms: a[self.st[j]:self.st[j+1]]+=v
        return a
    def equal(self,a,b): self.eq.append(a); self.b.append(b)
    def upper(self,a,b): self.ub.append(a); self.h.append(b)
    def freeze(self):
        self.A=csr_matrix(np.array(self.eq,dtype=int).reshape(-1,self.n))
        self.B=csr_matrix(np.array(self.ub,dtype=int).reshape(-1,self.n))
        self.b=np.array(self.b,dtype=int); self.h=np.array(self.h,dtype=int)
    def opt(self,c,extra=(),both=True):
        B,h=self.B,self.h
        if extra:
            B=vstack([B,csr_matrix([r for r,rhs in extra])],format="csr")
            h=np.r_[h,[rhs for r,rhs in extra]]
        z=linprog(c,A_eq=self.A,b_eq=self.b,A_ub=B,b_ub=h,
                  bounds=(0,None),method="highs-ds")
        assert z.success,z.message
        ix=np.flatnonzero(z.x>1e-10)
        A0=self.A[:,ix].toarray().astype(object); B0=B[:,ix].toarray().astype(object)
        for cap in (1000,10**5,10**7):
            x,D=ints(z.x[ix],cap)
            if (all(x>=0) and all(A0@x==self.b.astype(object)*D)
                    and all(B0@x<=h.astype(object)*D)): break
        else: raise ArithmeticError(("primal",z.fun))
        obj=F(int(c[ix]@x),D)
        if both or obj!=0:
            iy=np.flatnonzero(abs(z.eqlin.marginals)>1e-10)
            ig=np.flatnonzero(abs(z.ineqlin.marginals)>1e-10)
            A1=self.A[iy,:].T.toarray().astype(object)
            B1=B[ig,:].T.toarray().astype(object)
            for cap in (1000,10**5,10**7):
                w,D=ints(np.r_[z.eqlin.marginals[iy],z.ineqlin.marginals[ig]],cap)
                y,g=w[:len(iy)],w[len(iy):]
                if (all(g<=0) and all(A1@y+B1@g<=D*c.astype(object))
                        and F(int(self.b[iy]@y+h[ig]@g),D)==obj): break
            else: raise ArithmeticError(("dual",str(obj)))
        return obj

def census(a,b):
    s=a-2*b
    def natural(p): return (F(max(0,b-p*s)),F(min(b,(4-p)*s)))
    def core(L,j,es,p):
        m,vs=masks(es,p)
        L.equal(L.row((j,1)),a)
        for v in vs: L.equal(L.row((j,bit(m,v))),b)
        for e in es:
            lo,hi=natural(p[e]); u,v=E[e]
            J=L.row((j,bit(m,u)*bit(m,v)))
            if lo>0: L.upper(-J,-int(lo))
            if 0<hi<b: L.upper(J,int(hi))
        return m
    bands={p:Counter() for p in (1,2,3,4)}
    example={}
    for d,es in enumerate(sides):
        L=LP([76,len(masks(es,P)[0])])
        m=core(L,1,es,P)
        L.equal(L.row((0,1)),a)
        for i in range(9): L.equal(L.row((0,bit(R,i))),b)
        for k in range(32):
            L.equal(L.row((0,(pat(R,[0,1,4,5,6])==k).astype(int)),
                          (1,-(pat(m,[0,8,9,7,11])==k).astype(int))),0)
        L.freeze()
        for p in bands:
            dist=min(2*p,9-2*p)
            for i in range(9):
                J=L.row((0,bit(R,i)*bit(R,(i+dist)%9)))
                iv=(L.opt(J),-L.opt(-J))
                bands[p][iv]+=2  # two dihedral maps for an unordered rim-endpoint pair
                example.setdefault((p,iv),(d,i))
    M=LP([len(masks(range(30),H)[0]),1])
    mh=core(M,0,range(30),H); M.freeze()
    slack=M.row((1,1))
    J=[M.row((0,bit(mh,u)*bit(mh,v))) for u,v in E]
    @lru_cache(None)
    def compatible(key):
        extra=[]
        for e,(l,h) in key:
            extra.extend(((-l.denominator*(J[e]+slack),-l.numerator),
                          (h.denominator*(J[e]-slack),h.numerator)))
        return M.opt(slack,extra,both=False)==0
    assert compatible(())
    counts=Counter(); samples={}
    for face in faces:
        for ivs in it.product(*(bands[H[e]] for e in face)):
            active=[(e,iv) for e,iv in zip(face,ivs) if iv!=natural(H[e])]
            fail=next((k for k in range(1,len(active)+1)
                       if any(not compatible(sub) for sub in it.combinations(active,k))),0)
            counts[fail]+=math.prod(bands[H[e]][iv] for e,iv in zip(face,ivs))
            samples.setdefault(fail,(face,tuple(example[H[e],iv] for e,iv in zip(face,ivs))))
    assert sum(counts.values())==20*36**3
    print("ratio",str(F(a,b)),"configurations by minimum number of conflicting lenses",
          "(0 means compatible):",[counts[k] for k in range(4)],
          "first examples:",samples,"exact host subproblems:",compatible.cache_info().currsize,
          flush=True)

for a,b in [(23,10),(30,13)]:
    census(a,b)
```
