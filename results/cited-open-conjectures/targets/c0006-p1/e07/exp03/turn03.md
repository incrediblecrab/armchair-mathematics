```python
from itertools import combinations
from math import comb
from time import monotonic
from pysat.solvers import Glucose3, Minisat22

seed = 0x67cc183e1f07ecfd8fd84fff3ffa7ff3ff81ffc04ffe0
red20 = {e for i,e in enumerate(combinations(range(20),2)) if seed >> i & 1}
edges = list(combinations(range(25),2))
E = {e:i for i,e in enumerate(edges,1)}
base = []
for a,b,c,d in combinations(range(25),4):
    base.append([-E[a,b],-E[b,c],-E[c,d],-E[a,d]])
assert len(base) == 12650

# P[t,i,j]: a blue alternating path can start with i,j (even t)
# or j,i (odd t), then continue strictly inside (i,j), for t vertices.
# Only forward implications are needed: every actual path forces its flag.
P = {(2,i,j):-E[i,j] for i,j in edges}
top = len(E)
for t in range(3,9):
    for i,j in edges:
        if j-i < t-1:
            continue
        if t < 8:
            top += 1
            P[t,i,j] = top
        out = [P[t,i,j]] if t < 8 else []
        if t % 2 == 0:
            previous = (P[t-1,k,j] for k in range(i+1,j-t+3))
        else:
            previous = (P[t-1,i,k] for k in range(i+t-2,j))
        for prev in previous:
            base.append([E[i,j],-prev,*out])

def fixed_units(l,r):
    units = []
    for (a,b),v in E.items():
        if b < 12:
            e = (a+l-1,b+l-1)
        elif a >= 12:
            e = (a-12+r-1,b-12+r-1)
        else:
            continue
        units.append([v if e in red20 else -v])
    assert len(units) == 144
    return units

def certify_witness(model):
    positive = set(x for x in model if x > 0)
    red = {e for e,x in E.items() if x in positive}
    c4 = sum((a,b) in red and (b,c) in red and (c,d) in red and (a,d) in red
             for a,b,c,d in combinations(range(25),4))
    p8 = sum((a,h) not in red and (b,h) not in red and (b,g) not in red
             and (c,g) not in red and (c,f) not in red and (d,f) not in red
             and (d,e) not in red for a,b,c,d,e,f,g,h in combinations(range(25),8))
    mask = sum(1 << (E[e]-1) for e in red)
    print("Mask",hex(mask),"red edges",len(red),"direct MC4/AP8",
          (c4,comb(25,4)),(p8,comb(25,8)),flush=True)
    assert c4 == p8 == 0
    assert len(red) >= 171 and max(sum(v in e for e in red) for v in range(25)) <= 14

def verify_rup(formula, trace):
    # Independent engine; never call solve(). Retaining deleted clauses is
    # sound because each retained clause was already proved from the input.
    count = 0
    with Minisat22(bootstrap_with=formula) as checker:
        for line in trace:
            if line.startswith("d"):
                continue
            literals = list(map(int,line.split()))
            assert literals and literals[-1] == 0
            c = literals[:-1]
            consistent,_ = checker.propagate(assumptions=[-v for v in c])
            assert not consistent, ("non-RUP clause",c)
            count += 1
            if not c:
                return count
            checker.add_clause(c)
        # Some solvers omit the empty clause for a root-level contradiction.
        assert not checker.propagate()[0], "no final unit-propagation contradiction"
    return count+1

# Test the remaining pair first. Then independently replay the entire family,
# without using the degree bound, edge lower bound, or previous exclusions.
first = [(1,3),(1,8),(2,3),(2,4),(2,5),(2,6)]
order = first + [(i,j) for i in range(1,10) for j in range(1,9) if (i,j) not in first]
end = monotonic()+265
checked,unknown = {},[]
print("Base variables/clauses:",top,len(base),flush=True)
for idx,(i,j) in enumerate(order):
    now = monotonic()
    if now >= end:
        unknown.extend(order[idx:])
        break
    seconds = min(end-now,45 if idx == 0 else max(2,(end-now)/(len(order)-idx)))
    deadline = now+seconds
    formula = fixed_units(i,j)+base
    with Glucose3(bootstrap_with=formula,with_proof=True) as prover:
        sat = None
        while sat is None and monotonic() < deadline:
            prover.conf_budget(2000)
            sat = prover.solve_limited()
        if sat is True:
            print("Candidate for 1-based starts",i,j,flush=True)
            certify_witness(prover.get_model())
            break
        if sat is None:
            unknown.append((i,j))
            print("Unresolved",i,j,flush=True)
            continue
        proof = prover.get_proof()
    checked[i,j] = verify_rup(formula,proof)
    print("RUP-checked UNSAT",i,j,"additions incl. contradiction",checked[i,j],flush=True)

print("Independently checked:",len(checked),"/ 72; unresolved in this run:",unknown)
if checked:
    print("Total/min/max RUP additions:",sum(checked.values()),min(checked.values()),max(checked.values()))
```
