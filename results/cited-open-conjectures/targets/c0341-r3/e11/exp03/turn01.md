```python
import itertools as it
import math
from fractions import Fraction as F
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
P = list(map(int, "432434111134112233132212414344"))
H = list(map(int, "332111344344331323434123411142"))
pent = [3, 27, 24, 26, 4]
C = [next(iter(set(E[pent[i-1]]) & set(E[pent[i]]))) for i in range(5)]
pos = [sum(9-2*P[e] for e in pent[:i]) for i in range(5)]
assert len(set(C)) == 5 and sum(9-2*P[e] for e in pent) == 9
faces = [tuple(t) for t in it.combinations(sorted(G), 3)
         if all(G.has_edge(u,v) for u,v in it.combinations(t,2))]
FE = [{E.index(e) for e in it.combinations(t,2)} for t in faces]
dual = nx.Graph()
dual.add_nodes_from(range(len(faces)))
for i,j in it.combinations(dual,2):
    if (FE[i] & FE[j]) - set(pent):
        dual.add_edge(i,j)
sides = sorted([sorted(set.union(*(FE[i] for i in cc)))
                for cc in nx.connected_components(dual)], key=len)
assert len(faces) == 20 and len(sides) == 2 and set(sides[0]) & set(sides[1]) == set(pent)
print("rim terminals, positions:", C, pos, "disk edge lists:", sides, flush=True)

R = np.array([m for m in range(512) if not m & (((m<<1)&511)|(m>>8))])
assert len(R) == 76
def bt(m,i): return (m>>i)&1
def pattern(m, places):
    return sum(bt(m,i)<<j for j,i in enumerate(places))
def act(m,s,t):
    return sum(int(bt(m,i))<<((s*i+t)%9) for i in range(9))
def terminal_masks(edges,p):
    vs = sorted(set(it.chain.from_iterable(E[e] for e in edges)))
    vm = sum(1<<v for v in vs)
    m = np.arange(4096)
    ok = (m & ~vm) == 0
    for e in edges:
        if p[e] == 4:
            u,v = E[e]
            ok &= (bt(m,u)*bt(m,v) == 0)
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
        self.cs = (csr_matrix(self.A),csr_matrix(self.B))
    def solve(self,c=None):
        if c is None: c = np.zeros(self.n,dtype=int)
        z = linprog(c,A_eq=self.cs[0],b_eq=self.b,A_ub=self.cs[1],b_ub=self.h,
                    bounds=(0,None),method="highs-ds")
        if not z.success:
            return z.status,None,None
        ix = np.flatnonzero(z.x>1e-10)
        q = [F(float(z.x[i])).limit_denominator(10**6) for i in ix]
        den = math.lcm(*(x.denominator for x in q))
        val = np.array([int(x*den) for x in q],dtype=object)
        if not (all(val>=0) and all(self.A[:,ix]@val == np.array(self.b,dtype=object)*den)
                and all(self.B[:,ix]@val <= np.array(self.h,dtype=object)*den)):
            return "unverified",None,None
        return 0,dict(zip(map(int,ix),q)),sum((int(c[i])*x for i,x in zip(ix,q)),F(0))

def core_rows(lp,block,m,vs,edges,p):
    lp.equal(lp.row((block,1)),7)
    for v in vs: lp.equal(lp.row((block,bt(m,v))),3)
    for e in edges:
        u,v = E[e]
        a = lp.row((block,bt(m,u)*bt(m,v)))
        if 3-p[e]>0: lp.upper(-a,p[e]-3)
        if 0<4-p[e]<3: lp.upper(a,4-p[e])
        # p=4 was enforced in terminal_masks.

def disks(which,symmetric=False):
    data = [terminal_masks(sides[d],P) for d in which]
    lp = LP([76]+[len(m) for m,_ in data])
    lp.equal(lp.row((0,1)),7)
    for i in range(9): lp.equal(lp.row((0,bt(R,i))),3)
    if symmetric:
        for i,m in enumerate(R):
            rep = min(act(m,s,t) for s in (-1,1) for t in range(9))
            if m != rep: lp.equal(lp.row((0,(R==m).astype(int)-(R==rep).astype(int))),0)
    for j,(d,(m,vs)) in enumerate(zip(which,data),1):
        core_rows(lp,j,m,vs,sides[d],P)
        for a in range(32):
            lp.equal(lp.row((0,(pattern(R,pos)==a).astype(int)),
                            (j,-(pattern(m,C)==a).astype(int))),0)
    lp.prepare()
    return lp

lp = disks([0,1],True)
status,x,_ = lp.solve()
print("one common D9-invariant full rim law, status:",status,flush=True)
if status == 0:
    print("nonzero rim masses:",[(int(R[i]),str(q)) for i,q in x.items() if i<76],
          "exact deficit:",sum((4-int(R[i]).bit_count())*q for i,q in x.items() if i<76),
          flush=True)

# For each lens attachment only its two terminal bits are shared with
# other lenses. With their singleton masses fixed, the joint law has one parameter.
# The two exact feasible endpoints certify their entire interval by interpolation.
intervals = {p:[] for p in (1,2,3,4)}
for d in range(2):
    lp = disks([d])
    for p in (1,2,3,4):
        dist = min(2*p,9-2*p)
        found = []
        for i in range(9):
            c = lp.row((0,bt(R,i)*bt(R,(i+dist)%9)))
            sl,_,lo = lp.solve(c)
            sh,_,neg = lp.solve(-c)
            if sl!=0 or sh!=0:
                print("endpoint witness failure:",d,p,i,sl,sh,flush=True)
                continue
            found.append((lo,-neg))
            intervals[p].append((d,i,lo,-neg))
        print("side, p, verified endpoint intervals in cyclic order:",d,p,
              [(str(l),str(h)) for l,h in found],flush=True)

# Stronger than testing a particular twist: seek a common host table whose
# overlap on every attached edge is in the intersection for ALL sides/twists.
m,vs = terminal_masks(range(30),H)
def host(edges):
    lp = LP([len(m)])
    core_rows(lp,0,m,vs,range(30),H)
    for e in edges:
        p = H[e]
        if len(intervals[p])!=18: return "missing disk certificate"
        lo = max(t[2] for t in intervals[p])
        hi = min(t[3] for t in intervals[p])
        if lo>hi: return "empty intersection"
        u,v = E[e]
        a = lp.row((0,bt(m,u)*bt(m,v)))
        lp.upper(-lo.denominator*a,-lo.numerator)
        lp.upper(hi.denominator*a,hi.numerator)
    lp.prepare()
    status,x,_ = lp.solve()
    if status==0 and len(edges)==30:
        print("universal host terminal mask:masses:",[(int(m[i]),str(q)) for i,q in x.items()],
              flush=True)
    return status
print("universal bands:",{p:(str(max(t[2] for t in v)),str(min(t[3] for t in v)))
                          for p,v in intervals.items() if v},flush=True)
status = host(list(range(30)))
print("simultaneously every lens, every attachment:",status,flush=True)
if status!=0:
    print("robust single-triangle host statuses:",[(f,host(es)) for f,es in zip(faces,FE)],flush=True)
```
