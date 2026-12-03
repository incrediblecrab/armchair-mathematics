```python
from pathlib import Path
import json

work = Path("pentagon22-36ksuos_")
solver_source = r'''
from collections import Counter
from fractions import Fraction
from math import lcm
from time import monotonic
import json
import numpy as np
from scipy.optimize import linprog

def prepare(R, x):
    n = len(R)
    T = sorted(R[x])
    interior = sorted(set(range(n)) - {x, *T})
    adj = [sum(1 << u for u in row) for row in R]
    base = sum(1 << v for v in interior)
    compat = [base & ~(z | (1 << v)) for v,z in enumerate(adj)]
    columns = []

    def maximal(s, p, excluded):
        if not p:
            if not excluded:
                columns.append(s)
            return
        pivot = ((p | excluded) & -(p | excluded)).bit_length()-1
        choices = p & ~compat[pivot]
        while choices:
            bit = choices & -choices
            choices ^= bit
            k = bit.bit_length()-1
            maximal(s | bit, p & compat[k], excluded & compat[k])
            p ^= bit
            excluded |= bit

    for mask in range(8):
        s, allowed = 0, base
        for j,v in enumerate(T):
            if (mask >> j) & 1:
                s |= 1 << v
                allowed &= ~adj[v]
        maximal(s, allowed, 0)
    bits = np.array(columns, dtype=np.int64)
    B = ((bits[None,:] >> np.arange(n)[:,None]) & 1).astype(np.int8)
    E = np.zeros((4,len(bits)+1),dtype=np.int8)
    E[0,:-1], E[1:,:-1] = 1, B[T]
    U = np.zeros((len(interior)+3,len(bits)+1),dtype=np.int8)
    U[:-3,:-1], U[-3:,-1] = -B[interior], 1
    obj = np.zeros(len(bits)+1)
    obj[-1] = -1
    return T, interior, adj, columns, B, E, U, obj

def solve_mark(R, x, a, data):
    T, interior, adj, columns, B, E, U, obj = data
    b,c = sorted(set(T)-{a})
    U[-3,:-1] = B[a] & B[b]
    U[-2,:-1] = B[a] & B[c]
    U[-1,:-1] = B[a] & B[b] & B[c]
    # The last variable t >= 0 tightens all three requested bounds.
    # Since h_abc >= 0, t <= 1 even without an explicit upper bound.
    res = linprog(obj,A_eq=E,b_eq=[8,3,3,3],
                  A_ub=U,b_ub=[-3]*len(interior)+[2,2,1],method="highs-ds")
    if not res.success:
        return {"issue":res.message,"status":int(res.status)}

    pos = np.flatnonzero(res.x[:-1] > 1e-10)
    for bound in (10000, 1000000, 100000000):
        z = [Fraction(float(res.x[j])).limit_denominator(bound) for j in pos]
        D = lcm(*(q.denominator for q in z))
        atoms = {columns[j]:q.numerator*(D//q.denominator) for j,q in zip(pos,z) if q}
        if sum(atoms.values()) != 8*D or min(atoms.values(),default=0)<0:
            continue
        def weight(k):
            return sum(m for s,m in atoms.items() if s & k == k)
        if any(weight(1<<v) != 3*D for v in T):
            continue
        if any(weight(1<<v) < 3*D for v in interior):
            continue
        # Maximal interiors suffice for the LP: extend each atom at fixed
        # terminal mask to dominate its interior marginals. Undo the surplus
        # here by splitting integer mass, never changing a terminal.
        for v in interior:
            k = 1<<v
            excess = weight(k) - 3*D
            if excess:
                for s in list(atoms):
                    if s & k:
                        moved = min(excess,atoms[s])
                        atoms[s] -= moved
                        if not atoms[s]:
                            del atoms[s]
                        atoms[s^k] = atoms.get(s^k,0)+moved
                        excess -= moved
                        if not excess:
                            break
            assert excess == 0
        h = [weight((1<<a)|(1<<b)),weight((1<<a)|(1<<c)),
             weight((1<<a)|(1<<b)|(1<<c))]
        if any(i > d*D for i,d in zip(h,(2,2,1))):
            continue
        assert sum(atoms.values()) == 8*D and all(m > 0 for m in atoms.values())
        assert all(weight(1<<v) == (0 if v==x else 3*D) for v in range(len(R)))
        assert all(not (s & adj[v]) for s in atoms for v in range(len(R)) if s>>v&1)
        return {"D":D,"h":h,"atoms":list(atoms.items())}
    return {"issue":"rational reconstruction failed","float_t":float(res.x[-1])}

def sweep(records, certpath, seconds):
    clock = monotonic()
    done = 0
    if certpath.exists():
        with certpath.open() as f:
            for i,line in enumerate(f):
                assert json.loads(line)[0]==i
                done += 1
    with certpath.open("a") as out:
        for i in range(done,len(records)):
            if monotonic()-clock > seconds:
                break
            R, marks = records[i]
            rows, last_x = [], -1
            for x,a,k in marks:
                if x != last_x:
                    data, last_x = prepare(R,x), x
                rows.append([x,a,k,solve_mark(R,x,a,data)])
            out.write(json.dumps([i,rows],separators=(",",":"))+"\n")
            if (i+1)%100 == 0:
                out.flush()
                print("completed graphs",i+1,"seconds this run",round(monotonic()-clock,1),flush=True)
    stats, weighted = Counter(), Counter()
    best, issues = None, []
    with certpath.open() as f:
        for line in f:
            i,rows = json.loads(line)
            for x,a,k,r in rows:
                if "issue" in r:
                    issues.append((i,x,a,r))
                    continue
                D = r["D"]
                h = list(map(lambda z: Fraction(z,D),r["h"]))
                t = min(2-h[0],2-h[1],1-h[2])
                stats[t] += 1
                weighted[t] += k
                score = (t,D,len(r["atoms"]),i,x,a)
                if best is None or score < best[0]:
                    best = score,r
    print("graphs completed",i+1,"of",len(records),
          "certified marked orbits by attained simultaneous slack",
          {str(t):k for t,k in sorted(stats.items())},
          "directed marks",{str(t):k for t,k in sorted(weighted.items())},
          "unresolved",len(issues),"first issues",issues[:3],flush=True)
    if best:
        (t,D,L,i,x,a),r = best
        print("example graph index, x,a",i,x,a,"adjacency",records[i][0],
              "atoms (mask,numerator), probability denominator",r["atoms"],8*D,
              "overlaps in eighths",[str(Fraction(v,D)) for v in r["h"]],flush=True)
'''
with (work/"solve_marks.py").open("x") as f:
    f.write(solver_source)
exec(solver_source)
with (work/"order22.json").open() as f:
    records = json.load(f)
sweep(records,work/"cert22.jsonl",245)
```
