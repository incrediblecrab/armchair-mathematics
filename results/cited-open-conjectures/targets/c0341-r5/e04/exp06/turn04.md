```python
from itertools import combinations
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from pysat.solvers import Solver

# Can the exact family maximum be certified with just 17 colors, not
# different denominator multiples for different LP witnesses?
start = monotonic()
seed = [(0,0,3,1),(0,0,6,3),(1,3,9,3)]
ext = [(0,0,7,3),(1,2,9,3),(1,2,10,3),(1,3,8,2),(0,7,11,3)]
def cross(a,b,c,d):
    return a<c<b<d or c<a<d<b

# Independent whole-graph odd-girth check on the parity double cover.
base = [(i,(i+1)%12,1) for i in range(12)] + [e[1:] for e in seed]
D = np.full((24,24),100,dtype=int)
np.fill_diagonal(D,0)
def insert(D,a,b,L):
    for j in (0,1):
        x,y = 2*a+j,2*b+(j^(L%2))
        D[x,y] = D[y,x] = min(D[x,y],L)
def close(D):
    for k in range(24):
        D[:] = np.minimum(D,D[:,k,None]+D[None,k,:])
for e in base: insert(D,*e)
close(D)
def legal(*extra):
    d=D.copy()
    for e in extra: insert(d,*e)
    close(d)
    return min(d[i,i^1] for i in range(24)) >= 7

P=[]; events=[]
for a,b in combinations(range(12),2):
    if b-a in (1,11): continue
    for L in (1,2,3):
        e=(a,b,L)
        if e in base or not legal(e): continue
        sides=[s for s in (0,1) if all(s!=t or not cross(a,b,c,d)
                                       for t,c,d,K in seed)]
        if sides:
            i=len(P); P.append(e)
            events.extend((s,i) for s in sides)
badpairs={(i,j) for i,j in combinations(range(len(P)),2) if not legal(P[i],P[j])}
assert (len(P),len(badpairs))==(58,52)
M=len(events)
conf=[0]*M; cnf=[]
for x,y in combinations(range(M),2):
    s,i=events[x]; t,j=events[y]
    if i==j or tuple(sorted((i,j))) in badpairs or (s==t and cross(*P[i][:2],*P[j][:2])):
        conf[x]|=1<<y; conf[y]|=1<<x
        cnf.append([-x-1,-y-1])
def accepts(h,L):
    return (h==0,h>=4,h<=3)[L-1]
def profile(labels):
    assert all(m.bit_count()==7 and m < (1<<17) for m in labels)
    assert all(accepts((labels[a]&labels[b]).bit_count(),L) for a,b,L in base)
    return sum(1<<i for i,(a,b,L) in enumerate(P)
               if not accepts((labels[a]&labels[b]).bit_count(),L))
def clause(m):
    return [x+1 for x,(s,i) in enumerate(events) if m>>i&1]

# Start with interval rim laws. Independently validate the representative
# 17-bit labels at every profile retained for the cover.
ivals=[sum(1<<((u+j)%17) for j in range(7)) for u in range(17)]
ends=[[(a,L) for a,b,L in base[12:] if b==v] for v in range(12)]
profiles={}
def rec(xs):
    j=len(xs)
    if j==12:
        if not xs[-1]&xs[0]: profiles.setdefault(profile(xs),tuple(xs))
        return
    last=ivals.index(xs[-1])
    for step in (7,8) if j==1 else (7,8,9,10):
        y=ivals[(last+step)%17]
        if all(accepts((xs[a]&y).bit_count(),L) for a,L in ends[j]):
            rec(xs+[y])
rec([ivals[0]])
rep={}
for m in sorted(profiles,key=lambda v:(v.bit_count(),v)):
    if not any(z&m==z for z in rep):
        rep[m]=profiles[m]
assert len(rep)==53

states=np.array([m for m in range(4096) if not m&((m<<1 & 4095)|m>>11)])
V=np.array([states>>i&1 for i in range(12)])
def law(chosen,limit):
    edges=base[12:]+[P[i] for i in chosen]
    keep=np.ones(len(states),dtype=bool)
    rows=[np.ones(len(states)),*V]; lo=[17]+[7]*12; hi=lo.copy()
    for a,b,L in edges:
        h=V[a]*V[b]
        if L==1:
            keep &= h==0
        else:
            rows.append(h); lo.append(4 if L==2 else 0); hi.append(7 if L==2 else 3)
    A=np.array(rows)[:,keep]
    z=milp(np.zeros(keep.sum()),integrality=np.ones(keep.sum()),
           bounds=Bounds(0,17),constraints=LinearConstraint(A,lo,hi),
           options={'time_limit':limit,'mip_rel_gap':0})
    if z.x is None: return None,z.message
    v=np.rint(z.x).astype(int)
    assert min(v)>=0 and all(A@v>=lo) and all(A@v<=hi)
    traces=np.repeat(states[keep],v).tolist()
    labels=tuple(sum(((m>>i)&1)<<c for c,m in enumerate(traces)) for i in range(12))
    fail=profile(labels)
    assert not any(fail>>i&1 for i in chosen)
    return labels,"certified"

chosen=[P.index(e[1:]) for e in ext]
xs,msg=law(chosen,25)
print("25-vertex extremizer integral (17:7):",msg,
      "rim 17-bit masks",None if xs is None else list(xs),flush=True)
if xs is not None: rep[profile(xs)]=xs

with Solver(name='g4',bootstrap_with=cnf+[clause(m) for m in rep]) as sol:
    calls=0
    while monotonic()-start<210:
        if not sol.solve():
            # Minimize the cover by deletion; passing UNSAT rules out even
            # abstract pairwise-compatible page selections missed by all laws.
            core=list(rep)
            for m in list(core):
                with Solver(name='g4',bootstrap_with=cnf+[clause(z) for z in core if z!=m]) as t:
                    if not t.solve(): core.remove(m)
            assert all(profile(rep[m])==m for m in core)
            print("ALL seams certified (17:7); integer programs",calls,
                  "cover size",len(rep),"irredundant size",len(core),
                  "surviving interval witnesses",sum(m in profiles for m in core),
                  flush=True)
            break
        model={x for x in sol.get_model() if x>0}
        selection=sum(1<<x for x in range(M) if x+1 in model)
        for x in range(M):
            if not conf[x]&selection: selection|=1<<x
        chosen=[i for x,(s,i) in enumerate(events) if selection>>x&1]
        assert legal(*(P[i] for i in chosen))
        xs,msg=law(chosen,8); calls+=1
        if xs is None:
            print("integer-cover construction stopped:",msg,"calls",calls,
                  "extra paths",[(s,*P[i]) for x,(s,i) in enumerate(events)
                                 if selection>>x&1],flush=True)
            break
        m=profile(xs)
        assert m not in rep
        rep[m]=xs; sol.add_clause(clause(m))
    else:
        print("integer cover unfinished after",calls,"integer programs",flush=True)
```
