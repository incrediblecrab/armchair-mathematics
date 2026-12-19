```python
from itertools import product, permutations
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

# Search the whole dyadic family at once. An atom (C,t) says that the
# outgoing capacity of cut C is <= t*q-1. Every carry must have a bad cut.
start = time.monotonic()
arcs = [(7,i) for i in range(3)] + [(j,8) for j in range(3,7)]
arcs += [(i,j) for i in range(3) for j in range(3,7)]
U = np.array([[(m>>i)&1 for i in range(9)] for m in range(512)], dtype=int)
D = np.array([U[:,u]*(1-U[:,v]) for u,v in arcs]).T
H = np.array([h for h in product(*map(range,(4,4,4,3,3,3,3)))
              if (7+sum(h))%3 == 0])
R = np.array([U[:,v]-U[:,u] for u,v in arcs[:7]]).T @ H.T
R += (U[:,7]-U[:,8])[:,None] * ((7+H.sum(1))//3)
R = R[:,(R <= np.maximum(0,D.sum(1)-1)[:,None]).all(0)]
masks = D @ (1<<np.arange(19))
def possible(m,t):
    s = m.bit_count()
    d = s-t-5
    return t>0 and (d<0 or (d==0 and s>=13) or (d>0 and 8*d<=s-13))
raw = []
for r in R.T:
    raw.append({(int(m),int(t)) for m,t in zip(masks,r) if possible(int(m),int(t))})
atoms0 = sorted(set.union(*raw))
# A stronger violation is redundant in a disjunction already containing
# one it implies: capacities on coordinates of J\I are each < q.
weaker = {a:{b for b in atoms0 if b!=a and a[1]+(b[0]&~a[0]).bit_count()<=b[1]}
          for a in atoms0}
clauses0 = [{a for a in cl if cl.isdisjoint(weaker[a])} for cl in raw]
atoms = sorted(set.union(*clauses0))
nv = len(atoms)
ids = {a:i+1 for i,a in enumerate(atoms)}
clauses = sorted({tuple(sorted(ids[a] for a in cl)) for cl in clauses0},key=len)
sat = Solver(name='g4',bootstrap_with=clauses)
pairct = impct = 0
for i,(m,t) in enumerate(atoms):
    for j in range(i):
        n,u = atoms[j]
        b = (m|n).bit_count()
        # Summing the two upper bounds covers the union; fill its
        # complement with q-1 per coordinate. Overlap only helps.
        slope = t+u+19-b
        if slope<=14 and 8*slope-(21-b)<105:
            sat.add_clause([-(i+1),-(j+1)])
            pairct += 1
        elif (n,u) in weaker[m,t]:
            sat.add_clause([-(i+1),j+1])
            impct += 1
        elif (m,t) in weaker[n,u]:
            sat.add_clause([-(j+1),i+1])
            impct += 1
print("carries, distinct irredundant clauses, atoms, clause width range, "
      "exact pair conflicts, implications:",R.shape[1],len(clauses),nv,
      (min(map(len,clauses)),max(map(len,clauses))),pairct,impct,flush=True)

P = [r+tuple(3+j for j in s)+tuple(7+4*i+j for i in r for j in s)
     for r in permutations(range(3)) for s in permutations(range(4))]
orbitmaps = np.empty((len(P),nv),dtype=int)
for i,(m,t) in enumerate(atoms):
    js = [j for j in range(19) if m>>j&1]
    orbitmaps[:,i] = [ids[sum(1<<p[j] for j in js),t] for p in P]
row = np.array([[(m>>j)&1 for j in range(19)] for m,t in atoms],dtype=int)
threshold = np.array([t for m,t in atoms])
sat.set_phases([-i for i in range(1,nv+1)])
hist = Counter()
learned = set()
it = 0
while time.monotonic()-start < 215:
    if not sat.solve():
        print("UNSAT: all capacities excluded for every real q>=8 obeying "
              "the integer unit gaps, hence for every dyadic q>=8.",flush=True)
        break
    pos = np.array([x-1 for x in sat.get_model() if x>0 and x<=nv],dtype=int)
    C = np.vstack((np.eye(19,dtype=int),row[pos]))
    T = np.r_[np.ones(19,dtype=int),threshold[pos]]
    # Seek a fractional cover of the 19 coordinates. Its upper bound
    # on total length is A*q-B, A=sum(t*w), B=sum(w). A<=14 and
    # 8*A-B<105 contradict 14*q-7 uniformly on q>=8.
    res = linprog(8*T-1,A_ub=np.vstack((-C.T,T)),
                  b_ub=np.r_[-np.ones(19),14],bounds=(0,None),method="highs")
    if not res.success or res.fun >= 105-1e-8:
        # Distinguish an actual dyadic integer candidate from a relaxation.
        for q in (8,16,32,64,128,256,512,1024,4096,65536):
            from scipy.optimize import milp, Bounds, LinearConstraint
            ans = milp(np.zeros(19),integrality=np.ones(19),
                       bounds=Bounds(0,np.full(19,q-1)),
                       constraints=[LinearConstraint(row[pos],-np.inf,threshold[pos]*q-1),
                                    LinearConstraint(np.ones((1,19)),14*q-7,14*q-7)],
                       options={"time_limit":3})
            if ans.x is None:
                continue
            c = np.rint(ans.x).astype(np.int64)
            if (min(c)<0 or max(c)>=q or c.sum()!=14*q-7 or
                    not np.all((D@c)[:,None].__lt__(q*R).any(0))):
                continue
            print("EXACT COUNTEREXAMPLE:",q,c.tolist(),flush=True)
            print("covering bad cuts (19-bit outgoing mask, threshold):",
                  [atoms[i] for i in pos if row[i]@c < q*threshold[i]],flush=True)
            break
        else:
            print("Unresolved LP-compatible pattern; no verified dyadic candidate:",
                  [atoms[i] for i in pos],flush=True)
        break
    nz = np.flatnonzero(res.x>1e-8)
    w = [Fraction(float(res.x[i])).limit_denominator(10**6) for i in nz]
    den = lcm(*(v.denominator for v in w))
    numer = [int(v*den) for v in w]
    A = sum(v*int(T[i]) for i,v in zip(nz,numer))
    B = sum(numer)
    assert all(v>=0 for v in numer)
    assert all(sum(v*int(C[i,j]) for i,v in zip(nz,numer))>=den for j in range(19))
    assert A<=14*den and 8*A-B<105*den
    core = [int(pos[i-19]) for i in nz if i>=19]
    assert core
    hist[len(core)] += 1
    for tup in {tuple(sorted(v)) for v in orbitmaps[:,core].tolist()}:
        if tup not in learned:
            learned.add(tup)
            sat.add_clause([-x for x in tup])
    it += 1
    if it in (1,10,100,500,2000,5000):
        print("checked conflict covers / distinct orbit clauses / seconds:",
              it,len(learned),round(time.monotonic()-start,1),flush=True)
else:
    print("Time budget reached; global exclusion incomplete.",flush=True)
print("exact conflict covers by size, distinct learned conflicts:",dict(hist),len(learned))
```
