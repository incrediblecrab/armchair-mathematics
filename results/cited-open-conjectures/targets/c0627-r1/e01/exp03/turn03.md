```python
from itertools import combinations, permutations, product
from collections import defaultdict
from time import monotonic
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from pysat.card import ITotalizer
from pysat.solvers import Solver

start = monotonic()
E = list(combinations(range(6), 2))
ei = {e:i for i,e in enumerate(E)}
V = np.array([[int(v in e) for e in E] for v in range(6)], dtype=int)
perm = np.array([[ei[tuple(sorted((p[i],p[j])))] for i,j in E]
                 for p in permutations(range(6))])
# Variable X(e,k): capacity of edge e is at least k, 1 <= k <= 8.
def X(e,k):
    return 8*e+k
s = Solver(name='cadical153')
for e in range(15):
    for k in range(2,9):
        s.add_clause([-X(e,k),X(e,k-1)])
tot = ITotalizer(lits=[-i for i in range(1,121)],ubound=48,top_id=120)
s.append_formula(tot.cnf.clauses)
top = tot.top_id
# A lexicographically maximal relabeling survives these symmetry restrictions.
for i,j in E:
    pfx = 0
    for v in range(6):
        if v in (i,j):
            continue
        a,b = (ei[tuple(sorted((v,t)))] for t in (i,j))
        for k in range(8,0,-1):
            x,y = X(a,k),X(b,k)
            gate = [-pfx] if pfx else []
            s.add_clause(gate+[x,-y])
            top += 1
            s.add_clause(gate+[-x,-y,top])
            s.add_clause(gate+[x,y,top])
            pfx = top
for e in range(1,15):
    for k in range(1,9):
        s.add_clause([-X(e,k),X(0,k)])

seen = set()
def block(x):
    key = bytes(x)
    if key in seen:
        return
    seen.add(key)
    s.add_clause([-X(e,k) for e,k in enumerate(key) if k])

# Exact seed certificates: a 15-edge factor modulo 3 scaled by 3.
inner = [z for z,e in enumerate(E) if 5 not in e]
outer = [z for z,e in enumerate(E) if 5 in e]
a = np.zeros((3**10,15),dtype=np.int16)
a[:,inner] = list(product(range(3),repeat=10))
a[:,outer] = (-(a@V[:5].T))%3
seed = a[(a.sum(1)==15)&((a@V[5])%3==0)]
for row in seed:
    block((3*row).astype('B').tobytes())

# A second exact seed: two disjoint simple 5-edge graphs of identical
# labeled degrees, with 4 copies of one and 5 copies of the other.
groups = defaultdict(list)
for es in combinations(range(15),5):
    groups[tuple(V[:,es].sum(1))].append(sum(1<<e for e in es))
for group in groups.values():
    for g in group:
        for h in group:
            if not g&h:
                block(bytes(4*((g>>e)&1)+5*((h>>e)&1) for e in range(15)))
print("verified seed exclusion clauses",len(seen),flush=True)

# Exact cut oracle, only needed if the witness generator does not find a factor.
C = np.array(list(product(range(3),repeat=6)))
D = ((C==1).astype(int)-(C==2)).astype(np.int16)
W = np.array([((C[:,i]==2)&(C[:,j]!=1)).astype(int)
             +((C[:,j]==2)&(C[:,i]!=1)).astype(int) for i,j in E],np.int16).T
H = np.array([h for h in product(range(5),repeat=6) if sum(h)==10],np.int16)
DH = 9*(H@D.T)
def exact_targets(m):
    idx=np.flatnonzero(np.all(9*H<=V@m,axis=1))
    w=W@m
    idx=idx[np.all(DH[idx]+w>=0,axis=1)]
    if not len(idx):
        return []
    L=DH[idx]+w
    for z,c in enumerate(C):
        left=set(np.flatnonzero(c==0))
        tau=np.zeros(len(idx),int)
        while left:
            todo=[left.pop()]
            part=todo[:]
            while todo:
                u=todo.pop()
                add=[v for v in left if m[ei[tuple(sorted((u,v)))]]>0]
                left.difference_update(add)
                todo.extend(add)
                part.extend(add)
            cross=sum(m[ei[tuple(sorted((u,v)))]] for u in part for v in np.flatnonzero(c==2))
            tau+=(H[idx][:,part].sum(1)+cross)%2
        keep=L[:,z]>=tau
        idx,L=idx[keep],L[keep]
        if not len(idx):
            break
    return H[idx].tolist()

A=np.block([[V,-9*np.eye(6,dtype=int)],[np.ones((1,15),int),np.zeros((1,6),int)]])
rhs=[0]*6+[45]
con=LinearConstraint(A,rhs,rhs)
rng=np.random.default_rng(763)
def witness(m):
    r=milp(np.r_[rng.random(15),np.zeros(6)],integrality=np.ones(21),
           bounds=Bounds(np.zeros(21),np.r_[m,(V@m)//9]),constraints=con,
           options={'time_limit':1.})
    if r.x is not None:
        x=np.rint(r.x[:15]).astype(int)
        if x.sum()==45 and np.all(x>=0) and np.all(x<=m) and np.all((V@x)%9==0):
            return x
    hs=exact_targets(m)
    if not hs:
        return None
    d=9*np.array(hs[0])
    r=milp(np.zeros(15),integrality=np.ones(15),bounds=Bounds(np.zeros(15),m),
           constraints=LinearConstraint(V,d,d))
    x=np.rint(r.x).astype(int)
    assert np.all(V@x==d) and x.sum()==45 and np.all((0<=x)&(x<=m))
    return x

nr=0
for length in [85,80,76,75,74,73]:
    while monotonic()-start<225:
        s.conf_budget(18000)
        ans=s.solve_limited(assumptions=[-tot.rhs[120-length]])
        if ans is None:
            continue
        if not ans:
            print("EXHAUSTIVE UNSAT: every profile of length >=",length,
                  "has a verified 45-factor; oracle profiles",nr,"clauses",len(seen),
                  "seconds",round(monotonic()-start,1),flush=True)
            break
        model=set(s.get_model())
        m=np.array([sum(X(e,k) in model for k in range(1,9)) for e in range(15)])
        assert m.sum()>=length
        x=witness(m)
        if x is None:
            print("CUT-CERTIFIED BAD",m.tolist(),"length",m.sum(),"q=9",
                  "number of feasible target tuples: 0",flush=True)
            break
        for row in x[perm].astype('B'):
            block(row.tobytes())
        nr+=1
        if nr in (10,50,150,400,1000):
            print("progress",length,nr,len(seen),round(monotonic()-start,1),flush=True)
    else:
        print("budget reached at",length,"oracle profiles",nr,"clauses",len(seen),flush=True)
        break
    if ans and x is None:
        break
print("edge order",E,flush=True)
```
