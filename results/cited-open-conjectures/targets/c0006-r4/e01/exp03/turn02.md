```python
from itertools import combinations, pairwise, chain
from math import comb
from multiprocessing import get_context
from time import monotonic
from tempfile import mkdtemp
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

old = int("154e3c507c7f0fc1fe1ff8ff83ff87ff82fffd7ffefffa0bfff1fff40", 16)
g = np.zeros((22, 22), dtype=bool)
for t, (a, b) in enumerate(combinations(range(22), 2)):
    g[a,b] = g[b,a] = (old >> t) & 1
print("22-vertex witness, . blue, R red:")
for i in range(22):
    print(" "*(i+1) + "".join("R" if x else "." for x in g[i,i+1:]))
out = Path(mkdtemp(prefix="ord413b-"))
print("artifact directory:", out, flush=True)

def search(method):
    n, k, ell = 24, 4, 8
    edges = list(combinations(range(n), 2))
    eid = np.zeros((n,n), dtype=np.int16)
    for t,(a,b) in enumerate(edges,1):
        eid[a,b] = eid[b,a] = t
    mc = [[-int(eid[a,b]) for a,b in ((i,j),(j,h),(h,z),(i,z))]
          for i,j,h,z in combinations(range(n),4)]
    v = np.fromiter(chain.from_iterable(combinations(range(n),8)),
                    dtype=np.int16, count=8*comb(n,8)).reshape(-1,8)
    seq = [0,7,1,6,2,5,3,4]
    ap = np.stack([eid[v[:,a],v[:,b]] for a,b in pairwise(seq)],axis=1)
    assert len(mc)+len(ap)==746097
    near = np.flatnonzero(v[:,-1]-v[:,0] <= 10)
    del v
    phase = [t if 7 <= b-a < 21 else -t for t,(a,b) in enumerate(edges,1)]

    if method == "direct refinement":
        rng = np.random.default_rng(413)
        with Solver(name="g4", bootstrap_with=mc, with_proof=True) as s:
            for j in np.union1d(near, rng.choice(len(ap), 2000, replace=False)):
                s.add_clause(ap[j].tolist())
            s.set_phases(phase)
            last = monotonic()
            for step in range(10000):
                if not s.solve():
                    proof = s.get_proof()
                    p = out/"subset.drat"
                    p.write_text("\n".join(proof)+"\n")
                    print("UNCHECKED subformula UNSAT; replay against full CNF:",p,flush=True)
                    return
                model = s.get_model()
                red = np.array([False]+[x>0 for x in model[:len(edges)]])
                bad = np.flatnonzero(~red[ap].any(axis=1))
                if not len(bad):
                    break
                for j in rng.choice(bad,min(256,len(bad)),replace=False):
                    s.add_clause(ap[j].tolist())
                if monotonic()-last>12:
                    print(method, "round",step,"violated AP clauses",len(bad),flush=True)
                    last=monotonic()
            else:
                print("refinement limit",flush=True)
                return
    else:
        # Phase oracle only. H[t,i,j] allows the unfixed endpoint of the
        # first edge to range inward: upper endpoint for odd t, lower for even t.
        with Solver(name="cadical195", bootstrap_with=mc, with_proof=True) as s:
            h = {}
            top = len(edges)
            for t in range(1,8):
                for i,j in edges:
                    if j-i<t:
                        continue
                    e = int(eid[i,j])
                    dest = []
                    if t<7:
                        top += 1
                        h[t,i,j] = top
                        dest = [top]
                        inner = (t,i,j-1) if t%2 else (t,i+1,j)
                        if inner in h and t%2:
                            s.add_clause([-h[inner]]+dest)
                    source = [e]
                    if t>1:
                        prev = (t-1,i+1,j) if t%2 else (t-1,i,j-1)
                        source.append(-h[prev])
                    s.add_clause(source+dest)
                if t%2==0:
                    for (u,i,j),x in h.items():
                        if u==t and (t,i+1,j) in h:
                            s.add_clause([-h[t,i+1,j],x])
            s.set_phases(phase)
            if not s.solve():
                print("phase oracle UNSAT; not a direct-CNF certificate",flush=True)
                return
            model = s.get_model()

    positive = set(x for x in model if 0 < x <= len(edges))
    red = {p for t,p in enumerate(edges,1) if t in positive}
    cycles = sum(all(p in red for p in ((a,b),(b,c),(c,d),(a,d)))
                 for a,b,c,d in combinations(range(n),4))
    paths = sum(not any(p in red for p in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
                for a,b,c,d,e,f,g,h in combinations(range(n),8))
    assert cycles==paths==0
    mask = sum(1<<t for t,p in enumerate(edges) if p in red)
    print(method,"24-vertex model",hex(mask),"MC4",cycles,"AP8",paths,flush=True)
    with Solver(name="cadical195", bootstrap_with=mc, with_proof=True) as full:
        for row in ap:
            full.add_clause(row.tolist())
        witness = [i if i in positive else -i for i in range(1,len(edges)+1)]
        assert full.solve(assumptions=witness)
    (out/"sat24.txt").write_text(hex(mask))
    print("SAT certificate checked against all 746097 clauses",flush=True)

ctx = get_context("fork")
for method, seconds in [("direct refinement",85),("compact phase oracle",185)]:
    p = ctx.Process(target=search,args=(method,))
    p.start()
    p.join(seconds)
    if p.is_alive():
        p.terminate()
        p.join()
        print(method,"timeout; no conclusion",flush=True)
    elif p.exitcode:
        print(method,"worker exit",p.exitcode,flush=True)
    if (out/"sat24.txt").exists() or (out/"subset.drat").exists():
        break
```
