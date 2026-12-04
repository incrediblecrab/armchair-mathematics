```python
# Compute the complete three-lens spectrum. Project each disk onto
# (total mass, endpoint overlap) over the already certified ratio range.
import itertools as it
import math
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

L, U = F(23,10), F(37,16)
E = sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
P = list(map(int,"432434111134112233132212414344"))
H = list(map(int,"332111344344331323434123411142"))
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
        self.st=np.cumsum([0]+widths+[1]); self.n=int(self.st[-1])
        self.eq=[]; self.b=[]; self.ub=[]; self.h=[]
        self.T=np.zeros(self.n,dtype=int); self.T[-1]=1
        self.upper(*self.low(L)); self.upper(*self.high(U))
    def row(self,*terms):
        a=np.zeros(self.n,dtype=int)
        for j,v in terms: a[self.st[j]:self.st[j+1]]+=v
        return a
    def equal(self,a,b): self.eq.append(a); self.b.append(b)
    def upper(self,a,b): self.ub.append(a); self.h.append(b)
    def low(self,t): return -t.denominator*self.T,-t.numerator
    def high(self,t): return t.denominator*self.T,t.numerator
    def freeze(self):
        self.A=csr_matrix(np.array(self.eq,dtype=int))
        self.B=csr_matrix(np.array(self.ub,dtype=int))
        self.b=np.array(self.b,dtype=int); self.h=np.array(self.h,dtype=int)
    def opt(self,c,extra=()):
        B,h=self.B,self.h
        if extra:
            B=vstack([B,csr_matrix([r for r,k in extra])],format="csr")
            h=np.r_[h,[k for r,k in extra]]
        z=linprog(c,A_eq=self.A,b_eq=self.b,A_ub=B,b_ub=h,
                  bounds=(0,None),method="highs-ds")
        assert z.success,z.message
        ix=np.flatnonzero(z.x>1e-10)
        Ap=self.A[:,ix].toarray().astype(object); Bp=B[:,ix].toarray().astype(object)
        for cap in (1000,10**5,10**7):
            x,D=ints(z.x[ix],cap)
            if (all(x>=0) and all(Ap@x==self.b.astype(object)*D)
                    and all(Bp@x<=h.astype(object)*D)): break
        else: raise ArithmeticError(("primal",z.fun))
        obj=F(int(c[ix]@x),D)
        assert ix[-1]==self.n-1
        t=F(int(x[-1]),D)
        iy=np.flatnonzero(abs(z.eqlin.marginals)>1e-10)
        ig=np.flatnonzero(abs(z.ineqlin.marginals)>1e-10)
        Ad=self.A[iy,:].T.toarray().astype(object)
        Bd=B[ig,:].T.toarray().astype(object)
        for cap in (1000,10**5,10**7):
            w,D=ints(np.r_[z.eqlin.marginals[iy],z.ineqlin.marginals[ig]],cap)
            y,g=w[:len(iy)],w[len(iy):]
            if (all(g<=0) and all(Ad@y+Bd@g<=D*c.astype(object))
                    and F(int(self.b[iy]@y+h[ig]@g),D)==obj): break
        else: raise ArithmeticError(("dual",str(obj)))
        return obj,t

def core(M,j,m,vs,es,p):
    M.equal(M.row((j,1))-M.T,0)
    for v in vs: M.equal(M.row((j,bit(m,v))),1)
    for e in es:
        k=p[e]; u,v=E[e]
        J=M.row((j,bit(m,u)*bit(m,v)))
        M.upper(-J-k*M.T,-1-2*k)
        if k<4: M.upper(J-(4-k)*M.T,-2*(4-k))

def envelope(M,J):
    # For a convex lower envelope, minimizing vertical distance from
    # a secant either certifies a whole facet or exposes another vertex.
    vl=M.opt(J,[M.high(L)])[0]
    vu=M.opt(J,[M.low(U)])[0]
    def split(a,va,b,vb):
        slope=(vb-va)/(b-a)
        n,d=slope.numerator,slope.denominator
        val,t=M.opt(d*J-n*M.T,[M.low(a),M.high(b)])
        if val==d*va-n*a:
            return [(slope,va-slope*a)]
        assert val<d*va-n*a and a<t<b
        v=(val+n*t)/d
        return split(a,va,t,v)+split(t,v,b,vb)
    return set(split(L,vl,U,vu))

def natural(p,t,sign):
    return max(0,1-p*(t-2)) if sign==1 else -min(1,(4-p)*(t-2))

choices={p:Counter() for p in (1,2,3,4)}
example={}
for side,es in enumerate(sides):
    m,vs=masks(es,P)
    M=LP([76,len(m)])
    M.equal(M.row((0,1))-M.T,0)
    for i in range(9): M.equal(M.row((0,bit(R,i))),1)
    core(M,1,m,vs,es,P)
    for k in range(32):
        M.equal(M.row((0,(pat(R,[0,1,4,5,6])==k).astype(int)),
                      (1,-(pat(m,[0,8,9,7,11])==k).astype(int))),0)
    M.freeze()
    for p in choices:
        dist=min(2*p,9-2*p)
        for i in range(9):
            J=M.row((0,bit(R,i)*bit(R,(i+dist)%9)))
            sig=tuple(sorted((sign,s,b) for sign in (-1,1)
                             for s,b in envelope(M,sign*J)
                             if any(s*t+b>natural(p,t,sign) for t in (L,U))))
            choices[p][sig]+=2
            example.setdefault((p,sig),(side,i))
print("distinct exact projected polygons per label:",
      [len(c) for c in choices.values()],flush=True)

m,vs=masks(range(30),H)
M=LP([len(m)]); core(M,0,m,vs,range(30),H); M.freeze()
J=[M.row((0,bit(m,u)*bit(m,v))) for u,v in E]
@lru_cache(None)
def opt(key):
    extra=[]
    for e,sig in key:
        for sign,s,b in sig:
            D=math.lcm(s.denominator,b.denominator)
            extra.append((int(s*D)*M.T-sign*D*J[e],-int(b*D)))
    return M.opt(M.T,extra)[0]

hist=Counter(); ranks=Counter(); examples={}
for face in faces:
    for sigs in it.product(*(choices[H[e]] for e in face)):
        active=tuple((e,s) for e,s in zip(face,sigs) if s)
        val=opt(active)
        mult=math.prod(choices[H[e]][s] for e,s in zip(face,sigs))
        hist[val]+=mult
        # Minimum number of these attachments needed to attain this
        # configuration's optimum, not merely to exceed the host ratio.
        rank=next(k for k in range(len(active)+1)
                  if any(opt(sub)==val for sub in it.combinations(active,k)))
        ranks[val,rank]+=mult
        examples.setdefault((val,rank),(face,tuple(example[H[e],s] for e,s in zip(face,sigs))))
assert sum(hist.values())==20*36**3
for val in sorted(hist):
    print("chi_f",str(val),"count",hist[val],"by minimum attaining subset size",
          [ranks[val,k] for k in range(4)],
          "example at most demanding rank",examples[val,max(k for k in range(4) if ranks[val,k])],
          flush=True)
print("exact projected host optima checked:",opt.cache_info().currsize,flush=True)
```
