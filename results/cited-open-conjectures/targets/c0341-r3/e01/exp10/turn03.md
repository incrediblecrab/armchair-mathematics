```python
import time, itertools, math
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Exhaust period two. A common colored column for circumferences 4 and 6
# allows concatenation, covering every even circumference >= 4.
start=time.monotonic()
end=start+250
X=np.array(list(itertools.product((1,2,3),repeat=7)),dtype=np.int8)
N=len(X)
eligible=np.ones((N,N),dtype=bool)
for j in range(3):
    h=X[:,j]; k=X[:,j+1]; v=X[:,4+j]
    # One length-three diagonal and two unit edges.
    eligible &= ~((h[:,None]==1)&(v[None,:]==1))
    eligible &= ~((v[:,None]==1)&(k[:,None]==1))
    # No diagonal: the unsubdivided horizontal/vertical grid is bipartite.
    # A length-five cycle must therefore subdivide a four-cycle once.
    eligible &= (h+k+v)[:,None]+v[None,:]!=5
eligible &= eligible.T.copy()
# At circumference 4 also check the horizontal rings: 2*(h_A+h_B) is even.
minimal=eligible.copy()
for j in range(7):
    ix=np.flatnonzero(X[:,j]==3)
    shorter=ix-2*3**(6-j)
    minimal[ix,:] &= ~eligible[shorter,:]
    minimal[:,ix] &= ~eligible[:,shorter]
print('period-two labeled profiles:',N*N,'eligible:',int(eligible.sum()),
      'parity-minimal:',int(minimal.sum()),flush=True)
minimal=np.triu(minimal)
def bits(b):
    return int.from_bytes(np.packbits(b,bitorder='little').tobytes(),'little')
pending=[bits(row) for row in minimal]
total=sum(x.bit_count() for x in pending)
del minimal,eligible
print('minimal up to phase swap:',total,flush=True)

class Joint:
    def __init__(self,t):
        self.t=t
        if t==5:
            adj=np.array([[(a-b)%5 in (1,4) for b in range(5)] for a in range(5)])
        else:
            labels=list(itertools.combinations(range(5),2))
            adj=np.array([[set(a).isdisjoint(b) for b in labels] for a in labels])
        m=self.m=len(adj)
        reach=self.reach=[np.eye(m,dtype=bool)]
        for _ in range(3): reach.append(reach[-1]@adj)
        self.s=S=Solver(name='g4')
        self.groups=[[] for _ in range(14)]
        self.diags=[]
        self.nc=4+3*4+5*4
        def var(v,c): return 1+m*v+c
        self.var=var
        self.gate=lambda j,L: self.nc*m+3*j+L
        for v in range(self.nc):
            S.add_clause([var(v,c) for c in range(m)])
            for a,b in itertools.combinations(range(m),2):
                S.add_clause([-var(v,a),-var(v,b)])
        S.add_clause([var(0,0)])
        def add(u,v,j):
            if j<0: self.diags.append((u,v))
            else: self.groups[j].append((u,v))
            for L in ((3,) if j<0 else (1,2,3)):
                guard=[] if j<0 else [-self.gate(j,L)]
                for a in range(m):
                    ok=np.flatnonzero(reach[L][a]).tolist()
                    for x,y in [(u,v),(v,u)]:
                        S.add_clause(guard+[-var(x,a)]+[var(y,b) for b in ok])
        for n,off in [(4,0),(6,12)]:
            def vert(i,j):
                return (0 if i%n==0 else off+4*(i%n))+j
            for i in range(n):
                base=7*(i%2)
                for j in range(4): add(vert(i,j),vert(i+1,j),base+j)
                for j in range(3):
                    add(vert(i,j),vert(i,j+1),base+4+j)
                    add(vert(i,j),vert(i+1,j+1),-1)
        self.groups=[np.array(e).T for e in self.groups]
    def run(self,u,v,budget):
        h=np.r_[X[u],X[v]].tolist()
        s=self.s
        s.conf_budget(budget)
        ok=s.solve_limited(assumptions=[self.gate(j,L) for j,L in enumerate(h)])
        if ok is not True: return ok,None,None
        model=set(s.get_model())
        c=np.array([next(a for a in range(self.m) if self.var(i,a) in model)
                    for i in range(self.nc)])
        assert all(self.reach[3][c[a],c[b]] for a,b in self.diags)
        compat=np.zeros((14,4),dtype=bool)
        for j,(a,b) in enumerate(self.groups):
            for L in (1,2,3):
                compat[j,L]=self.reach[L][c[a],c[b]].all()
            assert compat[j,h[j]]
        allowed=[compat[np.arange(q,q+7),X].all(axis=1) for q in (0,7)]
        return True,allowed,c.tolist()

oracles=[Joint(5),Joint(10)]
stats=Counter()
hard=[]
example=None
for i in range(N):
    if time.monotonic()>end: break
    while pending[i] and time.monotonic()<=end:
        j=(pending[i]&-pending[i]).bit_length()-1
        reasons=[]
        for o in oracles:
            ok,allowed,c=o.run(i,j,6000 if o.t==5 else 14000)
            stats[o.t,'calls']+=1
            if ok is not True:
                reasons.append('unsat' if ok is False else 'unknown')
                continue
            if o.t==10 and example is None:
                example=(X[i].tolist(),X[j].tolist(),reasons,c)
                print('first Petersen certificate after C5 failure:',example,flush=True)
            a,b=allowed
            clears=0
            for rows,cols in [(a,b),(b,a)]:
                mask=~bits(cols)
                for h in np.flatnonzero(rows):
                    z=pending[h]
                    pending[h]=z&mask
                    clears+=(z^pending[h]).bit_count()
            assert clears>0 and not pending[i]&(1<<j)
            stats[o.t,'minimal pairs certified']+=clears
            break
        else:
            hard.append((X[i].tolist(),X[j].tolist(),reasons))
            pending[i]^=1<<j
    if i%250==0:
        print('row',i,'remaining',sum(z.bit_count() for z in pending),'hard',len(hard),
              'seconds',round(time.monotonic()-start,1),flush=True)
print('totals',dict(stats),'unresolved examined',len(hard),'unexamined',sum(z.bit_count() for z in pending),
      'first unresolved',hard[:6],'seconds',round(time.monotonic()-start,1))
for o in oracles: o.s.delete()
```
