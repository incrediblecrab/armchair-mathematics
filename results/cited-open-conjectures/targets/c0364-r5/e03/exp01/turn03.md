```python
from itertools import product, combinations
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Exhaust the possible half-integral residues of vertex bases in the stars
# of the two coefficient-four controls, not just randomly chosen bases.
# For a residue p, four zero-boundary corrections d with
# d == p (mod 2) and A*d >= -(A*p mod 2) exclude the entire residue:
# h+d/2 is an integer hive for EVERY half-integral lift h of that residue.
start = monotonic()
prime = 2147483647

class Grid:
    def __init__(self,n):
        self.n = n
        pts = [(i,j) for i in range(n+1) for j in range(i+1)]
        self.ins = [p for p in pts if 0<p[1]<p[0]<n]
        self.rh = []
        for u,v in [((1,0),(1,1)),((0,1),(1,1)),((1,0),(0,-1))]:
            for i,j in pts:
                q = ((i,j),(i+u[0],j+u[1]),(i+v[0],j+v[1]),
                     (i+u[0]+v[0],j+u[1]+v[1]))
                if all(0<=y<=x<=n for x,y in q):
                    self.rh.append(q)
        self.A = [[sum(s for x,s in zip(q,(-1,1,1,-1)) if x==p)
                   for p in self.ins] for q in self.rh]
        self.mask = [sum(1<<j for j,x in enumerate(r) if x) for r in self.A]
        self.sparse = [[(j,x) for j,x in enumerate(r) if x] for r in self.A]
        self.counts = {}
    def tight(self,b,double):
        l,m,v = b
        n = self.n
        h = dict(zip(self.ins,double))
        for i in range(n+1):
            h[i,0] = 2*sum(l[:i])
            h[i,i] = 2*sum(v[:i])
        for j in range(n+1):
            h[n,j] = 2*(sum(l)+sum(m[:j]))
        sl = [-h[a]+h[c]+h[d]-h[e] for a,c,d,e in self.rh]
        assert min(sl)>=0
        return [i for i,x in enumerate(sl) if x==0 and self.mask[i]]

def rank_certificate(A,d):
    # Every square minor has absolute value <= 2^d by Hadamard, since
    # every restricted rhombus row has Euclidean norm <= 2.
    assert 2**d<prime
    E = {}
    for rr in A:
        r = rr[:]
        for j in range(d):
            a = r[j]%prime
            if not a: continue
            if j not in E:
                inv = pow(a,-1,prime)
                E[j] = [x*inv%prime for x in r]
                break
            u = E[j]
            for k in range(j+1,d):
                r[k] = (r[k]-a*u[k])%prime
            r[j] = 0
    null = []
    for free in range(d):
        if free in E: continue
        v = [0]*d
        v[free] = 1
        for j in sorted(E,reverse=True):
            v[j] = -sum(a*b for a,b in zip(E[j][j+1:],v[j+1:]))%prime
        null.append(v)
    return null

def residues(G,T):
    d = len(G.ins)
    A = [G.A[i] for i in T]
    assert not rank_certificate(A,d)
    assert len(T)<=128
    p = np.arange(1,1<<d,dtype=np.uint32)
    parity = np.zeros(1<<d,np.uint8)
    for j in range(d): parity[1<<j:2<<j] = 1-parity[:1<<j]
    lo = np.zeros(len(p),dtype=np.uint64)
    hi = np.zeros_like(lo)
    cnt = np.zeros(len(p),np.uint8)
    oddcnt = np.zeros(len(p),np.uint8)
    for j,i in enumerate(T):
        a = p&G.mask[i]
        e = 1-parity[a]
        cnt += e
        oddcnt += e*(a!=0)
        (lo if j<64 else hi)[:] |= e.astype(np.uint64)<<np.uint64(j%64)
    weight = np.zeros(1<<d,np.uint8)
    for j in range(d): weight[1<<j:2<<j] = 1+weight[:1<<j]
    keep = (cnt>=d)&(oddcnt>=weight[p])
    p,lo,hi = p[keep],lo[keep],hi[keep]
    def support(v):
        return sum(1<<j for j,a in enumerate(A)
                   if sum(x*y for x,y in zip(a,v))%prime)
    def filterout(mask):
        nonlocal p,lo,hi
        hit = (lo&np.uint64(mask&((1<<64)-1)))!=0
        if mask>>64: hit |= (hi&np.uint64(mask>>64))!=0
        p,lo,hi = p[hit],lo[hit],hi[hit]
    # Each nonzero test vector needs at least one active nonorthogonal row.
    constraints = set()
    for i in range(d):
        v = [0]*d
        v[i] = 1
        constraints.add(support(v))
        for j in range(i):
            for a in [-1,1]:
                v[j] = a
                constraints.add(support(v))
            v[j] = 0
    minimal = []
    for s in sorted(constraints,key=int.bit_count):
        if not any((s&t)==t for t in minimal):
            minimal.append(s)
            filterout(s)
    screened = len(p)
    ans = []
    while len(p):
        s = int(lo[0])+(int(hi[0])<<64)
        N = rank_certificate([r for j,r in enumerate(A) if s>>j&1],d)
        if not N:
            ans.append(int(p[0]))
            p,lo,hi = p[1:],lo[1:],hi[1:]
        else:
            before = len(p)
            for w in sorted(map(support,N),key=int.bit_count):
                filterout(w)
            assert len(p)<before
    return ans,screened

def corrections(G,p,radius):
    # Exact finite-domain SAT. Count up to four different correction vectors.
    d = len(G.ins)
    dom = [[a for a in range(-radius,radius+1) if (a-(p>>j))%2==0] for j in range(d)]
    variables = []
    top = 0
    with Solver(name='g3') as sol:
        for ds in dom:
            ids = list(range(top+1,top+len(ds)+1))
            top += len(ds)
            variables.append(dict(zip(ds,ids)))
            sol.add_clause(ids)
            for x,y in combinations(ids,2): sol.add_clause([-x,-y])
        for a,supp in zip(G.sparse,G.mask):
            low = -((p&supp).bit_count()%2)
            for vals in product(*(dom[j] for j,c in a)):
                if sum(c*x for (j,c),x in zip(a,vals))<low:
                    sol.add_clause([-variables[j][x] for (j,c),x in zip(a,vals)])
        hits = []
        while len(hits)<4 and sol.solve():
            model = set(sol.get_model())
            v = tuple(next(x for x,k in a.items() if k in model) for a in variables)
            assert all(sum(c*v[j] for j,c in a)>=-((p&s).bit_count()%2)
                       for a,s in zip(G.sparse,G.mask))
            hits.append(v)
            sol.add_clause([-a[x] for a,x in zip(variables,v)])
        return hits

g7,g8 = Grid(7),Grid(8)
cases = [
    ("rank7-four",g7,((5,5,4,2,2,2,0),(3,3,3,1),(8,6,5,4,3,2,2)),
     (26,34,37,38,44,45,42,48,51,52,46,52,55,56,56)),
    ("rank8-four",g8,((4,3,3,1,1,1,0,0),(5,3,3,2),(5,5,5,4,3,2,1,1)),
     (18,24,28,30,34,37,32,38,41,44,34,40,45,48,48,36,42,47,50,50,50)),
    ("rank7-six",g7,((3,2,2,1,1,0,0),(4,3,2,1),(5,4,4,3,1,1,1)),
     (16,20,24,23,28,31,25,30,33,34,26,31,35,36,36))
]
l7 = (9,8,8,3,3,2,0)
t7 = ((10,0,0,0),(2,2,0,0),(0,2,2,0),(5,5,1,1),
      (0,2,0,0),(1,0,3,0),(4,1,0,3))
for G,l,t in [(g7,l7,t7),(g8,tuple(x+2 for x in l7)+(0,),t7+((2,0,0,0),))]:
    b = (l,tuple(sum(row[j] for row in t)//2 for j in range(4)),
         tuple(x+sum(row)//2 for x,row in zip(l,t)))
    d = tuple(2*sum(l[:i])+sum(sum(row[:j]) for row in t[:i]) for i,j in G.ins)
    cases.append(("original"+str(G.n),G,b,d))

for label,G,b,h2 in cases:
    T = G.tight(b,h2)
    P,scr = residues(G,T)
    p0 = sum(1<<j for j,x in enumerate(h2) if x%2)
    assert p0 in P
    print(label,"tight nonconstant rows",len(T),"survive sparse bounds",scr,
          "rank-admissible nonzero residues",len(P),flush=True)
    stats = Counter()
    weak = []
    for p in P:
        if p not in G.counts:
            for r in (1,2,3):
                vs = corrections(G,p,r)
                if len(vs)==4: break
            G.counts[p] = (r,len(vs))
        r,c = G.counts[p]
        stats[r,c] += 1
        if c<4: weak.append(p)
    print("radius / capped universal correction count",dict(stats),
          "weak residue masks",weak[:24],"total weak",len(weak),flush=True)
    own = corrections(G,p0,G.counts[p0][0])
    print("seed residue",p0,"odd sites",[G.ins[j] for j in range(len(G.ins)) if p0>>j&1],
          "certified corrections",own,flush=True)
print("seconds",round(monotonic()-start,2))
```
