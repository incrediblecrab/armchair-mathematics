```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

# Allow arbitrary independent dyadic refinements in k fibers modulo q.
# A projected cube lifts if its non-full slots have independent rows mod 2:
# after fixing one selected representative per such slot, an odd Smith
# minor gives exactly (2^n/q)^(3-number_of_slots) lifts of the base triple.
rows = (1, 2, 4, 3, 5, 6, 7)
bases = [b for b in combinations(range(7), 3)
         if rows[b[0]] ^ rows[b[1]] ^ rows[b[2]]]
assert len(bases) == 28
outside = [tuple(i for i in range(7) if i not in b) for b in bases]

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def rank_cuts(q):
    groups = defaultdict(set)
    for x,y,z in combinations_with_replacement(range(q), 3):
        slots = (x,y,z,(x+y)%q,(x+z)%q,(y+z)%q,(x+y+z)%q)
        v = tuple(1 << t for t in slots)
        support = v[0]|v[1]|v[2]|v[3]|v[4]|v[5]|v[6]
        g = groups[support]
        for a,b,c,d in outside:
            g.add(v[a]|v[b]|v[c]|v[d])
    for support, masks in groups.items():
        minimal = []
        for f in sorted(masks, key=int.bit_count):
            if any(f & m == m for m in minimal):
                continue
            minimal.append(f)
            yield [-1-q-r for r in bits(f)] + [-1-r for r in bits(support ^ f)]

def search(q):
    start = monotonic()
    target = 5*q//8+1
    cap = min(q-1,12)
    S = list(range(1,q+1))            # nonempty fiber
    F = list(range(q+1,2*q+1))        # full fiber
    P = list(range(2*q+1,3*q+1))      # partially filled fiber
    card = CardEnc.atleast(S, bound=target, top_id=3*q, encoding=EncType.seqcounter)
    with ITotalizer(lits=P, ubound=cap, top_id=card.nv) as tot, Solver(name='g4') as sat:
        sat.append_formula(card.clauses)
        sat.append_formula(tot.cnf.clauses)
        for s,f,p in zip(S,F,P):
            sat.append_formula([[-f,s],[-p,s],[-p,-f],[-s,f,p]])
        cuts = 0
        for clause in rank_cuts(q):
            sat.add_clause(clause)
            cuts += 1
        print('q, strict support target, Smith lift cuts:',q,target,cuts,flush=True)
        for k in range(cap+1):
            sat.conf_budget(30000)
            res = sat.solve_limited(assumptions=[-tot.rhs[k]])
            print('q, partial-fiber cap, relaxation:',q,k,
                  {True:'SAT',False:'UNSAT',None:'budget exhausted'}[res],flush=True)
            if res:
                m = set(sat.get_model())
                full = [r for r in range(q) if F[r] in m]
                partial = [r for r in range(q) if P[r] in m]
                print('first possible template; full, partial:',full,partial,flush=True)
                assert len(full)+len(partial)>=target and len(partial)<=k
                return
            if res is None or monotonic()-start>85:
                return

for q in (8,16,32):
    search(q)
```
