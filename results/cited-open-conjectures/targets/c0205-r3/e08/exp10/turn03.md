```python
from pathlib import Path
import sys
sys.path.insert(0, "/tmp/five-route-c7624f4q")
import search as s
import numpy as np
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from time import monotonic

# Independent cut enumeration: try every old shore, without gluing triangles.
def audit_cuts(base, expected):
    adj = [sum(1 << y for x,y in base if x == i) for i in range(18)]
    pc = np.array([i.bit_count() for i in range(1 << 16)], dtype=np.int8)
    got = set()
    tested = 0
    for k in (2,3):
        size = 1 << (18-k)
        ix = np.arange(size,dtype=np.int32)
        for sep in combinations(range(18),k):
            S = sum(1 << i for i in sep)
            live = s.FULL ^ S
            vs = list(s.ids(live))
            cross = np.zeros(size,dtype=np.int16)
            expand = np.zeros(size,dtype=np.int32)
            for j,v in enumerate(vs):
                h = 1 << j
                back = sum(1 << i for i,w in enumerate(vs[:j]) if adj[v] >> w & 1)
                cross[h:2*h] = cross[:h] + (adj[v]&live).bit_count() - 2*pc[ix[:h]&back]
                expand[h:2*h] = expand[:h] | (1 << v)
            tested += size-2
            for m in np.flatnonzero(cross <= (6 if k==2 else 1)):
                u = int(expand[m]); w = live ^ u
                if not u or not w: continue
                f = tuple((x,y) for x in s.ids(u) for y in s.ids(adj[x]&w))
                assert len(f) == cross[m]
                if k==2:
                    if f and not any(len({x for x,y in g})==len({y for x,y in g})==len(g)<=5
                                     for i in range(len(f)) for g in [f[:i]+f[i+1:]]):
                        continue
                    placements = [(0,u,w)]
                else:
                    placements = [(1,u|(1<<18),w),(2,u,w|(1<<18))]
                for pos,U,W in placements:
                    if min(U.bit_count(),W.bit_count()) >= 2:
                        got.add((pos,U,W,f))
    assert got == set(expected), (len(got-set(expected)),len(set(expected)-got))
    return tested,len(got)

# Check the UNSAT proofs by reverse unit propagation against the input
# clauses and previously verified clauses. Ignoring deletion lines is safe.
def check_rup(cnf, proof):
    n = 0
    with Solver(name='m22', bootstrap_with=cnf) as chk:
        for line in proof:
            if line.startswith('d '): continue
            xs = list(map(int,line.split()))
            assert xs and xs.pop()==0
            ok,_ = chk.propagate(assumptions=[-x for x in xs])
            if ok:
                # Some solvers do not expose a contradiction already found
                # at level zero through propagate([]). Test unit propagation
                # with a fresh solver in that case, explicitly adding units.
                active = cnf + checked + [[-x] for x in xs]
                from pysat.engines import BooleanEngine
                # A short standalone unit-closure check, not SAT search.
                val = set()
                while True:
                    units = set()
                    conflict = False
                    for clause in active:
                        if any(v in val for v in clause): continue
                        un = [v for v in clause if -v not in val]
                        if not un: conflict = True; break
                        if len(un)==1: units.add(un[0])
                    if conflict or any(-v in units for v in units): break
                    if not units: raise AssertionError(('not RUP',xs))
                    val.update(units)
            chk.add_clause(xs)
            checked.append(xs)
            n += 1
            if not xs: return n
    raise AssertionError('no certified empty clause')

start = monotonic()
for name,G in [('prism',nx.circular_ladder_graph(6)),('g6',nx.from_graph6_bytes(b'KHaKAD@CH_`o'))]:
    E,base,colors,cuts = s.setup(G)
    print(name,'brute-force cut audit (tested old shores, identical retained cuts):',
          audit_cuts(base,cuts),flush=True)
    stats = Counter()
    for q0,a in colors:
        cnf,*_ = s.instance(base,cuts,q0,a)
        with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as sol:
            assert sol.solve() is False
            proof = sol.get_proof() or []
        if not any(line.strip()=='0' for line in proof): proof.append('0')
        checked = []
        steps = check_rup(cnf,proof)
        stats[q0,'orbits'] += 1
        stats[q0,'RUP additions'] += steps
        stats[q0,'max additions'] = max(stats[q0,'max additions'],steps)
    print(name,'verified proof totals:',sorted(stats.items()),'elapsed',round(monotonic()-start,1),flush=True)
```
