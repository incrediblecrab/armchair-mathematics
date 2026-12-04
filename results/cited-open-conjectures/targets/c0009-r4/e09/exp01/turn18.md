```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Degree 27, arbitrary level word. Test all cases in which the anchor's
# 27 blue neighbors occupy one CYCLIC interval. The anchor can be anywhere
# among the other 13 vertices; the linear cut can be anywhere, including
# inside any of the three levels. No forward rank-increasing edge is fixed.
start = monotonic()
N = 40
V, K, X = range(N), range(27), range(27,40)
P = (0,9,1,8,2,7,3,6,4,5)
paths = (P,tuple(9-i for i in P))

class Formula:
    def __init__(self,n=0): self.n,self.cl=n,[]
    def var(self): self.n+=1; return self.n
    def add(self,*l): self.cl.append(list(l))
    def both(self,*l):
        z=self.var()
        for v in l: self.add(-z,v)
        self.add(z,*[-v for v in l])
        return z
    def cap(self,l,k):
        enc=CardEnc.atmost(l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=enc.nv; self.cl.extend(enc.clauses)
    def prefixes(self,l,k):
        yes=self.var(); self.add(yes)
        H=[[yes]+[-yes]*k]
        for x in l:
            r=H[-1]; h=[yes]
            for t in range(1,k+1):
                if t>len(H): h.append(-yes); continue
                z=self.var(); a,b=r[t],r[t-1]
                self.cl.extend(([-a,z],[-b,-x,z],[-z,a,b],[-z,a,x]))
                h.append(z)
            H.append(h)
        return H

f=Formula()
E=[[0]*N for _ in V]
for i,j in combinations(V,2): E[i][j]=E[j][i]=f.var()
two={}
for i in V:
    for j in range(i+2,N):
        z=two[i,j]=f.var()
        for h in range(i+1,j): f.add(-E[i][h],-E[h][j],z)
for i in V:
    for j in range(i+4,N):
        for h in range(i+2,j-1): f.add(-E[i][j],-two[i,h],-two[h,j])
for i in V: f.cap([E[i][j] for j in V if i!=j],27)
f.cap([-E[i][j] for i,j in combinations(X,2)],68)

A={x:f.var() for x in X}
f.add(*A.values())
# More than one exterior vertex might qualify in a solution; only mark one.
f.cap(list(A.values()),1)
for x,z in A.items():
    for y in K: f.add(-z,E[x][y])
    for y in X:
        if y!=x: f.add(-z,-E[x][y])

G=[[f.var() for i in K] for _ in range(3)]
for i in K:
    f.add(*(g[i] for g in G))
    for p,q in combinations(G,2): f.add(-p[i],-q[i])
for g in G: f.cap(g,9)
for i,j in combinations(K,2):
    for h in range(3):
        for t in range(h+1): f.add(-G[h][i],-G[t][j],-E[i][j])
# Hall between consecutive full red levels supplies nine disjoint blue
# chains of length three. All their edges point forward. In particular
# rank-1 and rank-2 vertices have predecessors, and rank-0 and rank-1
# vertices have successors in the next rank. Prefix sizes are ordered.
T=[f.prefixes(g,9) for g in G]
for i in K:
    for h in (0,1):
        for t in range(1,10): f.add(-T[h+1][i+1][t],T[h][i+1][t])
        f.add(-G[h+1][i],*[f.both(G[h][j],E[j][i]) for j in range(i)])
        f.add(-G[h][i],*[f.both(G[h+1][j],E[i][j]) for j in range(i+1,27)])

# For a blue exterior edge x<y the chains whose last member sees x
# and those whose first member sees y must be disjoint.
H={}
for x in X:
    for h in (0,2):
        H[x,h]=f.prefixes([f.both(G[h][i],E[x][i]) for i in K],9)[-1]
for x,y in combinations(X,2):
    for t in range(1,10): f.add(-E[x][y],-H[x,2][t],-H[y,0][10-t])
# Propagate five-perimeters with a 3-vertex part in either interval.
for U,W in ((K,X),(X,K)):
    for y in W:
        left={i:f.var() for i in U}; right={i:f.var() for i in U}
        for i in U:
            for x in W:
                if x<y: f.add(-E[i][x],-E[x][y],left[i])
                if x>y: f.add(-E[i][x],-E[x][y],right[i])
        for i,j in combinations(U,2): f.add(-E[i][j],-left[j],-right[i])

def branch(cut):
    g=Formula(f.n)
    o=list(range(cut,N))+list(range(cut))
    L,R={},{}
    for t in range(2,11):
        for d in range(t-1,N):
            for i in range(N-d):
                j=i+d
                for H,J,sm,inn in ((L,R,(i,j-1),(i+1,j)),(R,L,(i+1,j),(i,j-1))):
                    z=[] if t==10 else [g.var()]
                    g.add(E[o[i]][o[j]],*([-J[t-1,*inn]] if t>2 else []),*z)
                    if z:
                        H[t,i,j]=z[0]
                        if (t,*sm) in H: g.add(-H[t,*sm],*z)

    corder=[i for i in o if i<27]
    for level in G:
        U=g.prefixes([level[i] for i in corder],10)
        near=[[g.var() for t in range(9)] for x in V]
        for j,i in enumerate(corder):
            for t in range(max(0,j-18),min(8,j)+1):
                z=g.both(level[i],U[j][t],-U[j][t+1])
                for x in V:
                    if i!=x:
                        g.add(-z,-near[x][t],E[i][x])
                        g.add(-z,near[x][t],-E[i][x])
        for x in V:
            j=sum(o.index(i)<o.index(x) for i in K)
            for t in range(10):
                guard=([level[x]] if x<27 else [])+[-U[j][t],U[j][t+1]]
                for p in paths:
                    h=p.index(t)
                    rs=[p[s] for s in (h-1,h+1) if 0<=s<10]
                    g.add(*guard,*[near[x][r-(r>t)] for r in rs])
    return g,o

def verify(m,o):
    pos={v for v in m if v>0}
    b=[[i!=j and E[o[i]][o[j]] in pos for j in V] for i in V]
    t=[[int(i!=j and not b[i][j]) for j in V] for i in V]
    for _ in range(3,11):
        t=[[sum(t[j][h] for h in range(min(i,j)+1,max(i,j))) if i!=j and not b[i][j]
            else 0 for j in V] for i in V]
    I=sum(t[i][j] for i,j in combinations(V,2))
    R=sum(t[j][i] for i,j in combinations(V,2))
    C=sum(b[a][v] and b[v][c] and b[c][d] and b[d][e] and b[e][a]
          for a,v,c,d,e in combinations(V,5))
    print("CANDIDATE blue upper-triangle row masks (absolute linear indices):",
          [sum(1<<j for j in range(i+1,N) if b[i][j]) for i in V],
          "I,R,C",I,R,C,flush=True)
    assert (I,R,C)==(0,0,0)
    raise SystemExit

def ask(s,ass,sec,o):
    timer=Timer(sec,s.interrupt); timer.start()
    try: ans=s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel(); timer.join(); s.clear_interrupt()
    if ans: verify(s.get_model(),o)
    return ans

# Reversal about core midpoint fixes its vertex set and pairs cuts c
# and (27-c) mod 40. It maps anchor x to (26-x) mod 40. A 27-vertex
# height-three neighborhood still has three full levels on reversal.
cuts=[0,28,13,33,1,29,12,32,2,30,11,31,3,10,4,9,5,8,6,7]
assert {k for c in cuts for k in (c,(27-c)%40)}==set(V)
remain={}
print("27-neighbor cyclic interval, all interleavings: base",f.n,len(f.cl),flush=True)
for idx,c in enumerate(cuts):
    g,o=branch(c)
    with Solver(name="m22",bootstrap_with=f.cl) as s:
        s.append_formula(g.cl)
        if ask(s,[],1.2,o) is False: rem=[]
        else:
            rem=[]
            for x in X:
                if ask(s,[A[x]],0.53,o) is False: s.add_clause([-A[x]])
                else: rem.append(x)
            left=[]
            for j,x in enumerate(rem):
                sec=max(.08,min(1.7,(start+13*(idx+1)-monotonic())/(len(rem)-j)))
                if ask(s,[A[x]],sec,o) is False: s.add_clause([-A[x]])
                else: left.append(x)
            rem=left
        remain[c]=rem
    print("cut",c,"unresolved anchor IDs:",rem,
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>267: break
print("Exact excluded (cut,anchor) cases including reflections:",
      2*sum(13-len(r) for r in remain.values()),"of",40*13)
```
