```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

# A fiber of Z/(2^n) over Z/q now has arbitrary internal structure.
# V[j,r] means its density is >j/8 (0<=j<8); V[8,r] means full.
# Test the odd-density window in which a smallest counterexample must lie.
D = 8
lines = [(0,1,3),(0,2,4),(1,2,5),(0,5,6),(1,4,6),(2,3,6)]
forms = (1,2,4,3,5,6,7)
bases = [b for b in combinations(range(7),3)
         if forms[b[0]] ^ forms[b[1]] ^ forms[b[2]]]
outs = [tuple(i for i in range(7) if i not in b) for b in bases]
assert len(bases)==28

def search(q, seconds):
    start = monotonic()
    V = [[1+j*q+r for r in range(q)] for j in range(D+1)]
    P = [1+(D+1)*q+r for r in range(q)]
    top = P[-1]
    triples = np.array([(x,y,z,(x+y)%q,(x+z)%q,(y+z)%q,(x+y+z)%q)
                        for x,y,z in combinations_with_replacement(range(q),3)],
                       dtype=np.int16)
    with Solver(name='g4') as sat:
        for r in range(q):
            for j in range(D):
                sat.add_clause([-V[j+1][r],V[j][r]])
            s,f,p = V[0][r],V[D][r],P[r]
            sat.append_formula([[-p,s],[-p,-f],[-s,f,p]])

        # U/8 >= true density >= L/8, with U=sum V[0:8], L=sum V[1:9].
        def card(lits, b, atleast):
            nonlocal top
            c = (CardEnc.atleast if atleast else CardEnc.atmost)(
                lits=lits,bound=b,top_id=top,encoding=EncType.seqcounter)
            sat.append_formula(c.clauses)
            top = max(top,c.nv)
        card([v for row in V[:D] for v in row],5*q*D//8+1,True)
        card([v for row in V[:D] for v in row[1::2]],5*q*D//16+1,True)
        card([v for row in V[1:] for v in row[1::2]],(q*D-1)//3,False)

        # Preload the unconditional independent-row Smith cuts.
        groups = defaultdict(set)
        for t in triples.tolist():
            v = [1<<r for r in t]
            support = 0
            for b in v: support |= b
            for a,b,c,d in outs:
                groups[support].add(v[a]|v[b]|v[c]|v[d])
        for support,ms in groups.items():
            kept = []
            for f in sorted(ms,key=int.bit_count):
                if any(f&m==m for m in kept): continue
                kept.append(f)
                sat.add_clause([-V[D if (f>>r)&1 else 0][r]
                                for r in range(q) if (support>>r)&1])
        del groups

        rest = [tuple(i for i in range(7) if i not in line) for line in lines]
        seen = set()
        def add_cut(t, groups_and_targets, lo):
            # All seven slots must be nonempty. In each specified group the
            # sum of its density lower endpoints must reach its target.
            need = [0]*7
            for group,target in groups_and_targets:
                for i in sorted(group,key=lambda i:(-lo[t[i]],i)):
                    need[i] = min(int(lo[t[i]]),target)
                    target -= need[i]
                assert target == 0
            for u in range(1,q,2):
                req = {}
                for r,j in zip(t,need):
                    h = u*int(r)%q
                    req[h] = max(req.get(h,0),j)
                clause = tuple(sorted(-V[j][h] for h,j in req.items()))
                if clause not in seen:
                    seen.add(clause)
                    sat.add_clause(list(clause))

        with ITotalizer(lits=P,ubound=q,top_id=top) as tot:
            sat.append_formula(tot.cnf.clauses)
            for k in range(q+1):
                assumption = [-tot.rhs[k]] if k < q else []
                rounds = 0
                while monotonic()-start < seconds:
                    sat.conf_budget(18000)
                    ok = sat.solve_limited(assumptions=assumption)
                    if ok is None:
                        if monotonic()-start < seconds: continue
                        break
                    if not ok:
                        print('q, cap, status, models cut:',q,k,'UNSAT',rounds,flush=True)
                        break
                    model = set(sat.get_model())
                    lo = np.array([max((j for j in range(D+1) if V[j][r] in model),
                                       default=-1) for r in range(q)],dtype=np.int16)
                    vals = lo[triples]
                    pos = vals.min(axis=1)>=0
                    added = len(seen)
                    # Given one specified slot, all other slots are individually
                    # uniform: every pair of distinct rows has a unit minor.
                    skip = vals.argmin(axis=1)
                    ids = np.flatnonzero(pos & (vals.sum(axis=1)-vals.min(axis=1)>=5*D))
                    for h in ids[:16]:
                        g = [i for i in range(7) if i!=skip[h]]
                        add_cut(triples[h],[(g,5*D)],lo)
                    # On each genuine Schur line, conditioning on its third slot
                    # makes the other two individually uniform. If their densities
                    # sum to >1, fix a compatible line assignment. Each outside
                    # slot is still uniform (odd 3x3 Smith minor); their four
                    # deficits totaling <1 force a simultaneous full cube.
                    for line,out in zip(lines,rest):
                        lv = vals[:,line]
                        good = (pos & (lv.sum(axis=1)-lv.min(axis=1)>=D)
                                    & (vals[:,out].sum(axis=1)>=3*D))
                        for h in np.flatnonzero(good)[:16]:
                            pair = sorted(line,key=lambda i:-lo[triples[h,i]])[:2]
                            add_cut(triples[h],[(pair,D),(out,3*D)],lo)
                    if len(seen)==added:
                        print('q, first surviving partial cap:',q,k,
                              'lower buckets (-1 empty, 8 full):',lo.tolist(),
                              'density cuts:',len(seen),flush=True)
                        return
                    rounds += 1
                else:
                    print('q, unresolved cap, cuts:',q,k,len(seen),flush=True)
                    return
                if ok is None:
                    print('q, unresolved cap, cuts:',q,k,len(seen),flush=True)
                    return

for q,seconds in [(8,35),(16,80),(32,110)]:
    search(q,seconds)
```
