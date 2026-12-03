```python
from tempfile import NamedTemporaryFile
from itertools import combinations, permutations
from collections import defaultdict
import json, zipfile, time
import numpy as np
from pysat.solvers import Solver

source = r'''
from itertools import combinations, permutations
from collections import defaultdict
from pysat.solvers import Solver

V = range(6)
B = [[i for i in V if m >> i & 1] for m in range(64)]

def tr(a):
    return [sum((1 << i) for i in V if a[i] >> j & 1) for j in V]

def nbr(a, s):
    v = 0
    for i in B[s]:
        v |= a[i]
    return v

def matrix(rows, offset):
    return [[offset + 6*i + j + 1 for j in V] for i in V]

def exact(clauses, vs, b):
    if not 0 <= b <= len(vs):
        clauses.append([])
        return
    clauses.extend([-v for v in s] for s in combinations(vs,b+1))
    clauses.extend(list(s) for s in combinations(vs,len(vs)-b+1))

def block_constraints(clauses, A, outside_rows, outside_cols):
    AT = list(zip(*A))
    for i in V:
        exact(clauses,A[i],4-outside_rows[i].bit_count())
        exact(clauses,AT[i],5-outside_cols[i].bit_count())
    for T, adj in ((A,outside_rows),(AT,outside_cols)):
        for u in range(1,64):
            # Forbid a zero rectangle violating internal Hall or expansion
            # of these at most six rows in the full augmented matrix.
            b = min(7-len(B[u]),4+nbr(adj,u).bit_count()-len(B[u]))
            if b <= 0:
                clauses.append([])
            elif b <= 6:
                clauses.extend([T[i][j] for i in B[u] for j in js]
                               for js in combinations(V,b))

def setup(es,F,data):
    H = [0]*6
    for i,j in es:
        H[i] |= 1 << j
    F = list(F)
    # P = augmented X->X, T = transpose of augmented Y->Y.
    P,T = matrix(6,0),matrix(6,36)
    clauses = []
    block_constraints(clauses,P,F,tr(H))
    block_constraints(clauses,T,tr(F),H)
    top = 72
    def new():
        nonlocal top
        top += 1
        return top
    zcache = {}
    def zero(side,u,j):
        key = (side,u,j)
        if key not in zcache:
            z = zcache[key] = new()
            A = (P,T)[side]
            clauses.extend([-z,-A[a][b]] for a in B[u] for b in B[j])
        return zcache[key]
    options = [defaultdict(set) for _ in es]
    for e,i,j,u,w in data:
        options[e][zero(0,u,j)].add(zero(1,w,i))
    active = []
    for opts in options:
        a = new()
        active.append(a)
        groups = []
        for p,ts in opts.items():
            g = new()
            clauses.append([-g,p])
            clauses.append([-g,*sorted(ts)])
            groups.append(g)
        clauses.append([-a,*groups])
    return clauses,active,H,P,T

def extract(model,P,T):
    positive = set(v for v in model if v>0)
    return [[sum(1<<j for j in V if A[i][j] in positive) for i in V]
            for A in (P,T)]

def bad_cuts(p,t,F,H,P,T):
    # All zero rectangles with nonempty shores totalling 10; each gives
    # a sound clause even when a different internal diagonal is chosen.
    rows = [p[i] | (F[i]<<6) for i in V] + [
        H[i] | (v<<6) for i,v in enumerate(tr(t))]
    unions = [0]*4096
    cuts = set()
    for l in range(1,4096):
        b = l & -l
        unions[l] = unions[l^b] | rows[b.bit_length()-1]
        q = 10-l.bit_count()
        missing = 4095 ^ unions[l]
        if q < 1 or missing.bit_count() < q:
            continue
        for js in combinations([i for i in range(12) if missing >> i & 1],q):
            c = tuple(sorted([P[i][j] for i in B[l&63] for j in js if j<6] +
                             [T[j-6][i] for i in B[l>>6] for j in js if j>=6]))
            cuts.add(c)
    return sorted(cuts)

def direct_certificate(p,t,F,H):
    # a[i], b[i] map row i to its chosen identity column on each shore.
    q = tr(t)
    a,b = [next(z for z in permutations(V)
                if all(A[i] >> z[i] & 1 for i in V)) for A in (p,q)]
    rows = []
    for i in V:
        rows.append(sum(1<<j for j in V if i!=j and p[i]>>a[j]&1) |
                    sum(1<<(6+j) for j in V if F[i]>>b[j]&1))
    for i in V:
        rows.append(sum(1<<j for j in V if H[i]>>a[j]&1) |
                    sum(1<<(6+j) for j in V if j!=i and q[i]>>b[j]&1))
    rev = [sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(12)]
    degrees = [(rev[i].bit_count(),rows[i].bit_count()) for i in range(12)]
    assert degrees == [(4,3)]*6 + [(3,4)]*6
    def reach(A,root,live,skip=None):
        seen = todo = 1<<root
        while todo:
            bit = todo & -todo
            i = bit.bit_length()-1
            targets = A[i]
            if skip is not None and i==skip[0]:
                targets &= ~(1<<skip[1])
            add = targets & live & ~seen
            todo = (todo^bit) | add
            seen |= add
        return seen
    deletions = [(s,4095 ^ sum(1<<i for i in s))
                 for k in range(3) for s in combinations(range(12),k)]
    checks = []
    for s,live in deletions:
        root = (live & -live).bit_length()-1
        fwd = reach(rows,root,live)
        back = reach(rev,root,live)
        assert fwd == back == live
        checks.append((s,fwd,back))
    cert = []
    for i,r in enumerate(rows):
        for j in range(12):
            if r>>j&1:
                for s,live in deletions:
                    if i in s or j in s:
                        continue
                    seen = reach(rows,i,live,(i,j))
                    if not seen>>j&1:
                        cert.append((i,j,s,seen))
                        break
                else:
                    raise AssertionError(("removable",i,j))
    assert len(cert)==42 and len(checks)==79
    return dict(degrees_in_out=degrees,arc_separator_reachable=cert,
                deletion_forward_reverse=checks)

def test(es,F,data,shrink=True):
    cs,acts,H,P,T = setup(es,F,data)
    refinements = 0
    with Solver(name='cadical195',bootstrap_with=cs) as sat:
        while sat.solve(assumptions=acts):
            p,t = extract(sat.get_model(),P,T)
            cuts = bad_cuts(p,t,F,H,P,T)
            if not cuts:
                return {"candidate":direct_certificate(p,t,F,H)}
            for cut in cuts:
                sat.add_clause(cut)
            refinements += 1
        raw = sat.get_core()
        core = list(raw or [])
        if shrink:
            for a in core[:]:
                if not sat.solve(assumptions=[v for v in core if v!=a]):
                    core.remove(a)
        return dict(unsat=True, obstructing_arcs=[es[acts.index(v)] for v in core],
                    strength_refinements=refinements)
'''
with NamedTemporaryFile(mode="w",prefix="matched12solver-",suffix=".py",
                       delete=False) as out:
    out.write(source)
    solverfile = out.name
print("solver module:",solverfile,flush=True)
exec(compile(source,solverfile,"exec"))

with zipfile.ZipFile("/tmp/matched12-6fy7ejsp.zip") as archive:
    for name,es,F,orbit in json.loads(archive.read("meta.json")):
        data = np.frombuffer(archive.read(name),dtype=np.uint8).reshape(-1,5).tolist()
        tic = time.monotonic()
        result = test(es,F,data)
        print(name,"H-M:",es[6:],"F row masks:",F,"orbit:",orbit,
              "records:",len(data),result,"sec:",round(time.monotonic()-tic,2),
              flush=True)
        if "candidate" in result:
            break
```
