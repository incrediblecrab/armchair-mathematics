```python
# Measure how much slack the same seam constructions have: can they
# preserve 23:10, the lower bound inherited from the uncut lens host?
import itertools as it
import math
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
P = list(map(int, "432434111134112233132212414344"))
H = list(map(int, "332111344344331323434123411142"))
pent = [3,27,24,26,4]
C = [next(iter(set(E[pent[i-1]]) & set(E[pent[i]]))) for i in range(5)]
pos = [sum(9-2*P[e] for e in pent[:i]) for i in range(5)]
faces = [tuple(t) for t in it.combinations(sorted(G),3)
         if all(G.has_edge(u,v) for u,v in it.combinations(t,2))]
FE = [{E.index(e) for e in it.combinations(t,2)} for t in faces]
dual = nx.Graph()
dual.add_nodes_from(range(20))
dual.add_edges_from((i,j) for i,j in it.combinations(range(20),2)
                    if (FE[i]&FE[j])-set(pent))
sides = sorted([sorted(set.union(*(FE[i] for i in cc)))
                for cc in nx.connected_components(dual)],key=len)
R = np.array([m for m in range(512) if not m & (((m<<1)&511)|(m>>8))])
def bit(m,i): return (m>>i)&1
def pat(m,places): return sum(bit(m,i)<<j for j,i in enumerate(places))
def act(m,s,t): return sum(int(bit(m,i))<<((s*i+t)%9) for i in range(9))
reps = np.array([min(act(m,s,t) for s in (-1,1) for t in range(9)) for m in R])

def masks(edges,p):
    vs = sorted(set(it.chain.from_iterable(E[e] for e in edges)))
    vm = sum(1<<v for v in vs)
    m = np.arange(4096)
    ok = (m & ~vm)==0
    for e in edges:
        if p[e]==4:
            u,v = E[e]
            ok &= (bit(m,u)*bit(m,v)==0)
    return m[ok],vs

class LP:
    def __init__(self,widths):
        self.n = sum(widths)
        self.s = np.cumsum([0]+widths)
        self.eq,self.b,self.ub,self.h = [],[],[],[]
    def row(self,*terms):
        a = np.zeros(self.n,dtype=int)
        for i,v in terms: a[self.s[i]:self.s[i+1]] += v
        return a
    def equal(self,a,b): self.eq.append(a); self.b.append(b)
    def upper(self,a,b): self.ub.append(a); self.h.append(b)
    def prepare(self):
        self.A = np.array(self.eq,dtype=int).reshape(-1,self.n)
        self.B = np.array(self.ub,dtype=int).reshape(-1,self.n)
        self.ca,self.cb = csr_matrix(self.A),csr_matrix(self.B)
    def solve(self,c=None):
        if c is None: c=np.zeros(self.n,dtype=int)
        z=linprog(c,A_eq=self.ca,b_eq=self.b,A_ub=self.cb,b_ub=self.h,
                  method="highs-ds",bounds=(0,None))
        if not z.success: return z.status,None,None
        ix=np.flatnonzero(z.x>1e-10)
        for bound in (1000,10**5,10**7):
            q=[Q(float(z.x[i])).limit_denominator(bound) for i in ix]
            den=math.lcm(*(r.denominator for r in q))
            a=np.array([int(r*den) for r in q],dtype=object)
            if (all(a>=0) and all(self.A[:,ix]@a==np.array(self.b,dtype=object)*den)
                    and all(self.B[:,ix]@a<=np.array(self.h,dtype=object)*den)):
                return 0,dict(zip(map(int,ix),q)),sum((int(c[i])*r for i,r in zip(ix,q)),Q(0))
        return "unverified",None,None

def core(lp,j,m,vs,edges,p):
    lp.equal(lp.row((j,1)),23)
    for v in vs: lp.equal(lp.row((j,bit(m,v))),10)
    for e in edges:
        u,v=E[e]
        a=lp.row((j,bit(m,u)*bit(m,v)))
        lo,hi=10-3*p[e],3*(4-p[e])
        if lo>0: lp.upper(-a,-lo)
        if 0<hi<10: lp.upper(a,hi)

def disk(which,sym=False):
    data=[masks(sides[d],P) for d in which]
    lp=LP([76]+[len(m) for m,_ in data])
    lp.equal(lp.row((0,1)),23)
    for v in range(9): lp.equal(lp.row((0,bit(R,v))),10)
    if sym:
        for i,r in enumerate(R):
            if r!=reps[i]:
                lp.equal(lp.row((0,(R==r).astype(int)-(R==reps[i]).astype(int))),0)
    for j,(d,(m,vs)) in enumerate(zip(which,data),1):
        core(lp,j,m,vs,sides[d],P)
        for a in range(32):
            lp.equal(lp.row((0,(pat(R,pos)==a).astype(int)),
                            (j,-(pat(m,C)==a).astype(int))),0)
    lp.prepare()
    return lp

lp=disk([0,1],True)
status,x,_=lp.solve(-lp.row((0,(R==0).astype(int))))
print("23:10 common invariant law:",status,
      None if x is None else [(int(r),str(x[i])) for i,r in enumerate(R)
                              if r==reps[i] and i in x],flush=True)

intervals={p:[] for p in (1,2,3,4)}
for d in range(2):
    lp=disk([d])
    for p in intervals:
        dist=min(2*p,9-2*p)
        v=[]
        for i in range(9):
            c=lp.row((0,bit(R,i)*bit(R,(i+dist)%9)))
            sl,_,lo=lp.solve(c)
            sh,_,neg=lp.solve(-c)
            v.append((lo,-neg) if sl==sh==0 else None)
        intervals[p].extend(v)
        print("side,label,distinct exact attained intervals:",d,p,
              sorted(set(map(str,v))),flush=True)

mh,vs=masks(range(30),H)
weighted_terminals={1,2,4,6,7,8,9,10,11}
paths=[(1,2,7),(4,10,3),(7,11,2),(8,9,2),(10,11,5)]
assert all(L in (2*H[E.index((u,v))],9-2*H[E.index((u,v))]) for u,v,L in paths)
value=sum(bit(mh,v) for v in weighted_terminals)
for u,v,L in paths:
    value += (np.maximum(0,L-1-bit(mh,u)-bit(mh,v))+1)//2
print("host witness W,A:",len(weighted_terminals)+sum(L-1 for _,_,L in paths),
      int(max(value)),flush=True)

def host(edges):
    lp=LP([len(mh)])
    core(lp,0,mh,vs,range(30),H)
    for e in edges:
        v=intervals[H[e]]
        if None in v: return "unverified interval",None
        lo,hi=max(q[0] for q in v),min(q[1] for q in v)
        if lo>hi: return "disjoint attained intervals",None
        u,w=E[e]
        c=lp.row((0,bit(mh,u)*bit(mh,w)))
        lp.upper(-lo.denominator*c,-lo.numerator)
        lp.upper(hi.denominator*c,hi.numerator)
    lp.prepare()
    status,x,_=lp.solve()
    return status,x
status,x=host(range(30))
print("23:10 universal host:",status,flush=True)
if status==0:
    print("host mask:masses:",[(int(mh[i]),str(q)) for i,q in x.items()],flush=True)
else:
    print("23:10 robust triangle statuses:",[(f,host(es)[0]) for f,es in zip(faces,FE)],
          flush=True)
```
