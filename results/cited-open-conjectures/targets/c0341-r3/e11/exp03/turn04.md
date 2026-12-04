```python
# Find the worst actual three-lens attachment, rather than requiring
# the same host table to work for incompatible choices of attachment.
import itertools as it
import math, time
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

start = time.monotonic()
E = sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
P = list(map(int,"432434111134112233132212414344"))
H = list(map(int,"332111344344331323434123411142"))
sides = [[2,3,4,23,24,26,27], sorted(set(range(30))-{2,23})]
C = [0,8,9,7,11]
pos = [0,1,4,5,6]
faces = [tuple(E.index(e) for e in it.combinations(t,2))
         for t in it.combinations(range(12),3) if all(e in E for e in it.combinations(t,2))]
assert len(faces)==20
R = np.array([m for m in range(512) if not m & (((m<<1)&511)|(m>>8))])
def bit(m,i): return (m>>i)&1
def pat(m,places): return sum(bit(m,i)<<j for j,i in enumerate(places))
def masks(edges,p):
    vs=sorted(set(it.chain.from_iterable(E[e] for e in edges)))
    m=np.arange(4096)
    ok=(m & ~sum(1<<v for v in vs))==0
    for e in edges:
        u,v=E[e]
        if p[e]==4: ok &= (bit(m,u)*bit(m,v)==0)
    return m[ok],vs
MD=[masks(es,P) for es in sides]
MH=masks(range(30),H)

class Model:
    def __init__(self,widths):
        self.st=np.cumsum([0]+widths+[1]); self.n=int(self.st[-1])
        self.eq=[]; self.b=[]; self.ub=[]; self.h=[]
        self.T=self.row((-1,1))
    def row(self,*terms):
        a=np.zeros(self.n,dtype=int)
        for j,v in terms:
            if j==-1: a[-1]+=v
            else: a[self.st[j]:self.st[j+1]]+=v
        return a
    def equal(self,a,b): self.eq.append(a); self.b.append(b)
    def upper(self,a,b): self.ub.append(a); self.h.append(b)
    def fix(self,t): self.equal(t.denominator*self.T,t.numerator)
    def freeze(self):
        self.A=csr_matrix(np.array(self.eq,dtype=int).reshape(-1,self.n))
        self.B=csr_matrix(np.array(self.ub,dtype=int).reshape(-1,self.n))
        self.b=np.array(self.b,dtype=int); self.h=np.array(self.h,dtype=int)
    def solve(self,c,extra=(),dual=False):
        B=self.B; h=self.h
        if extra:
            B=vstack([B,csr_matrix([r for r,rhs in extra])],format="csr")
            h=np.r_[h,[rhs for r,rhs in extra]]
        z=linprog(c,A_eq=self.A,b_eq=self.b,A_ub=B,b_ub=h,
                  bounds=(0,None),method="highs-ds")
        if z.status==2: return None
        assert z.success,z.message
        ix=np.flatnonzero(z.x>1e-10)
        A0=self.A[:,ix].toarray().astype(object); B0=B[:,ix].toarray().astype(object)
        def ints(vals,cap):
            q=[Q(float(x)).limit_denominator(cap) for x in vals]
            d=math.lcm(1,*(v.denominator for v in q))
            return np.array([int(v*d) for v in q],dtype=object),d
        for cap in (1000,10**5,10**7):
            x,D=ints(z.x[ix],cap)
            if (all(x>=0) and all(A0@x==self.b.astype(object)*D)
                    and all(B0@x<=h.astype(object)*D)): break
        else: raise ArithmeticError(("primal",z.fun))
        result=Q(int(c[ix]@x),D)
        if dual:
            iy=np.flatnonzero(abs(z.eqlin.marginals)>1e-10)
            ig=np.flatnonzero(abs(z.ineqlin.marginals)>1e-10)
            A1=self.A[iy,:].T.toarray().astype(object)
            B1=B[ig,:].T.toarray().astype(object)
            for cap in (1000,10**5,10**7):
                w,D=ints(np.r_[z.eqlin.marginals[iy],z.ineqlin.marginals[ig]],cap)
                y,g=w[:len(iy)],w[len(iy):]
                if (all(g<=0) and all(A1@y+B1@g<=D*c.astype(object))
                        and Q(int(self.b[iy]@y+h[ig]@g),D)==result): break
            else: raise ArithmeticError(("dual",result))
        return result

def core(M,j,data,es,p):
    m,vs=data
    M.equal(M.row((j,1))-M.T,0)
    for v in vs: M.equal(M.row((j,bit(m,v))),1)
    for e in es:
        u,v=E[e]; k=p[e]
        J=M.row((j,bit(m,u)*bit(m,v)))
        M.upper(-J-k*M.T,-1-2*k)
        if k<4: M.upper(J-(4-k)*M.T,-2*(4-k))
def disk(M,j,d):
    M.equal(M.row((j,1))-M.T,0)
    for i in range(9): M.equal(M.row((j,bit(R,i))),1)
    core(M,j+1,MD[d],sides[d],P)
    for a in range(32):
        M.equal(M.row((j,(pat(R,pos)==a).astype(int)),
                      (j+1,-(pat(MD[d][0],C)==a).astype(int))),0)
def rimjoint(M,j,p,i):
    dist=min(2*p,9-2*p)
    return M.row((j,bit(R,i)*bit(R,(i+dist)%9)))
def hostjoint(M,e):
    u,v=E[e]
    return M.row((0,bit(MH[0],u)*bit(MH[0],v)))
def joined(face,config):
    widths=[len(MH[0])]
    for d,i in config: widths.extend((76,len(MD[d][0])))
    M=Model(widths); core(M,0,MH,range(30),H)
    for k,(e,(d,i)) in enumerate(zip(face,config)):
        j=1+2*k
        disk(M,j,d)
        M.equal(rimjoint(M,j,H[e],i)-hostjoint(M,e),0)
    M.freeze()
    return M.solve(M.T,dual=True)

def minimal_bands(t):
    bands={p:{} for p in (1,2,3,4)}
    for d in (1,0):
        M=Model([76,len(MD[d][0])]); disk(M,0,d); M.fix(t); M.freeze()
        for p in bands:
            for i in range(9):
                J=rimjoint(M,0,p,i)
                l=M.solve(J); h=M.solve(-J)
                assert l is not None and h is not None
                bands[p].setdefault((l,-h),(d,i))
    # Attainment of both endpoints suffices for this reduction; no
    # claim based on a floating-point infeasibility is used as a bound.
    out={}
    for p,D in bands.items():
        out[p]=[(l,h,D[l,h]) for l,h in sorted(D)
                if not any((a,b)!=(l,h) and a>=l and b<=h for a,b in D)]
    return out

t=Q(23,10)
last=None
for step in range(15):
    bands=minimal_bands(t)
    M=Model([len(MH[0])]); core(M,0,MH,range(30),H); M.fix(t); M.freeze()
    J=[hostjoint(M,e) for e in range(30)]
    def test(face,opts):
        extra=[]
        for e,(l,h,di) in zip(face,opts):
            extra.extend(((-l.denominator*J[e],-l.numerator),
                          (h.denominator*J[e],h.numerator)))
        return M.solve(np.zeros(M.n,dtype=int),extra) is not None
    tested=0; bad=None
    for face in faces:
        for opts in it.product(*(bands[H[e]] for e in face)):
            tested+=1
            if not test(face,opts):
                bad=(face,tuple(v[2] for v in opts)); break
        if bad: break
    print("ratio",str(t),"minimal band counts",list(map(len,bands.values())),
          "corner tests",tested,"first blocked configuration",bad,flush=True)
    if bad is None:
        print("EXACT maximum over 20 faces and independent choices on all three rims:",
              str(t),"attained by",last or "every configuration (host lower bound)",
              "elapsed",round(time.monotonic()-start,1),flush=True)
        break
    next_t=joined(*bad)
    print("full unrestricted primal/dual optimum for that configuration:",str(next_t),flush=True)
    assert next_t is not None and next_t>t
    last=bad; t=next_t
    if time.monotonic()-start>235:
        print("verified lower bound; sweep not finished:",str(t),flush=True)
        break
```
