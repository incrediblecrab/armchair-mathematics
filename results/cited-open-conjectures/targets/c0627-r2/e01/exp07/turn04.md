```python
from itertools import product, permutations
from collections import Counter
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

# Extract a sufficient set of carry orbits and check a static UNSAT proof
# by unit propagation, independently of the incremental search's UNSAT flag.
start = monotonic()
E = [(7,i) for i in range(3)] + [(j,8) for j in range(3,7)]
E += [(i,j) for i in range(3) for j in range(3,7)]
U = np.array([[(s>>i)&1 for i in range(9)] for s in range(512)])
D = np.array([U[:,u]*(1-U[:,v]) for u,v in E]).T
H = np.array([h for h in product(*map(range,(4,4,4,3,3,3,3)))
              if (7+sum(h))%3 == 0])
R = np.array([U[:,v]-U[:,u] for u,v in E[:7]]).T @ H.T
R += (U[:,7]-U[:,8])[:,None] * ((7+H.sum(1))//3)
ok = (R <= np.maximum(0,D.sum(1)-1)[:,None]).all(0)
H,R = H[ok],R[:,ok]
masks = list(map(int,D @ (1<<np.arange(19))))

def contradictory(slope,gap):
    # slope*q-gap < 14*q-7 throughout q>=8
    return slope <= 14 and 8*slope-gap < 105

def implies(a,b):
    return a[1]+(b[0]&~a[0]).bit_count() <= b[1]

raw = [{(m,int(t)) for m,t in zip(masks,r) if t>0 and not
        contradictory(19-m.bit_count()+t,20-m.bit_count())} for r in R.T]
all_atoms = sorted(set.union(*raw))
weak = {a:{b for b in all_atoms if b!=a and implies(a,b)} for a in all_atoms}
cl = [{a for a in c if not (weak[a]&c)} for c in raw]
assert all(all(a in reduced or weak[a]&reduced for a in orig)
           for orig,reduced in zip(raw,cl))
atoms = sorted(set.union(*cl))
N = len(atoms)
ids = {a:i+1 for i,a in enumerate(atoms)}
clauses = [tuple(sorted(ids[a] for a in c)) for c in cl]
profiles = [tuple(sorted(h[:3],reverse=True))+tuple(sorted(h[3:],reverse=True))
            for h in H.tolist()]
keys = sorted(set(profiles))
neg = []
for i,(m,t) in enumerate(atoms):
    for j in range(i):
        n,u = atoms[j]
        b = (m|n).bit_count()
        if contradictory(t+u+19-b,21-b):
            neg.append((-i-1,-j-1))
        elif implies((m,t),(n,u)):
            neg.append((-i-1,j+1))
        elif implies((n,u),(m,t)):
            neg.append((-j-1,i+1))

P = [r+tuple(3+j for j in s)+tuple(7+4*i+j for i in r for j in s)
     for r in permutations(range(3)) for s in permutations(range(4))]
orbit = np.empty((len(P),N),dtype=int)
for i,(m,t) in enumerate(atoms):
    J = [j for j in range(19) if m>>j&1]
    orbit[:,i] = [ids[sum(1<<p[j] for j in J),t] for p in P]
rows = np.array([[(m>>j)&1 for j in range(19)] for m,t in atoms])
ts = np.array([t for m,t in atoms])
eye = np.eye(19,dtype=int)
learned = set()
denoms = Counter()
with Solver(name="g4",bootstrap_with=sorted(set(clauses),key=lambda c:(len(c),c))+neg) as s:
    s.set_phases(list(range(-1,-N-1,-1)))
    while s.solve():
        pos = np.array([v-1 for v in s.get_model() if v>0])
        C = np.vstack((eye,rows[pos]))
        T = np.r_[np.ones(19,dtype=int),ts[pos]]
        result = linprog(8*T-1,A_ub=np.vstack((-C.T,T)),
                         b_ub=np.r_[-np.ones(19),14],bounds=(0,None),method="highs")
        assert result.success and result.fun < 105-1e-8
        I = list(map(int,np.flatnonzero(result.x>1e-8)))
        w = [Fraction(float(result.x[i])).limit_denominator(10**6) for i in I]
        den = lcm(*(x.denominator for x in w))
        v = [int(x*den) for x in w]
        assert min(v)>0
        assert all(sum(x*int(C[i,j]) for i,x in zip(I,v))>=den for j in range(19))
        slope = sum(x*int(T[i]) for i,x in zip(I,v))
        assert slope<=14*den and 8*slope-sum(v)<105*den
        denoms[den] += 1
        core = [int(pos[i-19]) for i in I if i>=19]
        assert core
        for perm in orbit[:,core].tolist():
            clause = tuple(-x for x in sorted(perm))
            if clause not in learned:
                learned.add(clause)
                s.add_clause(clause)
base = neg+sorted(learned)
print("exact covering certificates by denominator:",sorted(denoms.items()),flush=True)
sel = {key:N+1+i for i,key in enumerate(keys)}
on = sorted(sel.values())
with Solver(name="g3",bootstrap_with=base) as s:
    for key,c in zip(profiles,clauses):
        s.add_clause((-sel[key],)+c)
    assert not s.solve(assumptions=on)
    on = sorted(s.get_core())
    freq = Counter(sel[k] for k in profiles)
    for v in sorted(on,key=lambda x:-freq[x]):
        if monotonic()-start>120:
            break
        if v in on and not s.solve(assumptions=[x for x in on if x!=v]):
            on = sorted(s.get_core())
keep = [k for k in keys if sel[k] in on]
cover = [c for k,c in zip(profiles,clauses) if sel[k] in on]
print("sufficient carry profiles (three row carries then four column carries):",keep)
print("number of profiles, labeled carries retained:",len(keep),len(cover),flush=True)

cnf = cover+base
with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as prover:
    assert not prover.solve()
    proof = prover.get_proof()
# Ignoring deletions is sound for reverse unit propagation (RUP).
# The checker never calls solve(), and verifies the empty clause explicitly.
checked = 0
with Solver(name="m22",bootstrap_with=cnf) as checker:
    for line in proof:
        if line.startswith("d"):
            continue
        xs = list(map(int,line.split()))
        assert xs and xs[-1]==0
        c = xs[:-1]
        conflict = not checker.propagate(assumptions=[-x for x in c])[0]
        assert conflict, ("non-RUP clause",checked,c)
        checker.add_clause(c)
        checked += 1
    assert not checker.propagate()[0], "no verified root contradiction"
print("STATIC UNSAT VERIFIED: clauses, RUP steps, seconds:",
      len(cnf),checked,round(monotonic()-start,1))
```
