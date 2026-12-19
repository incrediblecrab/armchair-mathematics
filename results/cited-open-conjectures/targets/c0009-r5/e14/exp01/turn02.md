```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(28)
pairs = list(combinations(V, 2))
E = {p: j for j, p in enumerate(pairs, 1)}
L = list(combinations(range(7), 2))
R = [(27-b, 27-a) for a,b in L]
nv = len(E)
base = []

def fresh():
    global nv
    nv += 1
    return nv

arc = {p: fresh() for p in pairs if 1 < p[1]-p[0] < 27}
for a,b,c in combinations(V,3):
    for p,x,y,sgn in (((a,c),(a,b),(b,c),1),
                       ((a,b),(a,c),(b,c),-1),
                       ((b,c),(a,b),(a,c),-1)):
        if p in arc:
            base.append((-E[x],-E[y],sgn*arc[p]))

states = {}
@cache
def path(k,l,r,d):
    assert r-l+1 >= k >= 2
    z = states[k,l,r,d] = fresh()
    skip = []
    if r-l+1 > k:
        s = path(k,l+1,r,1) if d else path(k,l,r-1,0)
        base.append((-s,z))
        skip = [s]
    e = E[l,r]
    if k == 2:
        base.append((e,z))
    else:
        t = path(k-1,l,r-1,0) if d else path(k-1,l+1,r,1)
        base.append((e,-t,z))
        base.append(tuple([-z,*skip,t]))
    base.append(tuple([-z,*skip,-e]))
    return z

for l,r in pairs:
    if r-l >= 8:
        base.extend(((E[l,r],-path(8,l+1,r,1)),
                     (E[l,r],-path(8,l,r-1,0))))
for (k,l,r,d), z in states.items():
    if (k-1,l,r,d) in states:
        base.append((-z,states[k-1,l,r,d]))

rank = (0,8,1,7,2,6,3,5,4)
def direct(s):
    for t in (s,s[::-1]):
        q = [t[j] for j in rank]
        yield tuple(E[min(a,b),max(a,b)] for a,b in zip(q,q[1:]))

for a in range(20):
    for rest in combinations(range(a+1,min(28,a+11)),8):
        base.extend(direct((a,*rest)))

end_paths = []
for k in (6,7):
    for inner in combinations(range(7),k):
        for outer in combinations(range(7,28),9-k):
            s = inner + outer
            end_paths.extend(direct(s))
            end_paths.extend(direct(tuple(27-j for j in reversed(s))))

cycles = [(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
          for a,b,c,d in combinations(V,4)]

def branch(i):
    units = [E[L[i]], *(-E[p] for j in range(i) for p in (L[j],R[j]))]
    fixed = set(units)
    def reduce(c):
        if any(x in fixed for x in c):
            return None
        return tuple(sorted(x for x in c if -x not in fixed))
    clauses = set()
    for c in base:
        s = reduce(c)
        if s is not None:
            clauses.add(s)
    for stream, width in ((end_paths,6),(cycles,3)):
        for c in stream:
            s = reduce(c)
            if s is not None and len(s) <= width:
                clauses.add(s)
    return [[x] for x in units] + sorted(clauses,key=lambda c:(len(c),c)), units

def check_proof(cnf, solver):
    h = sha256()
    steps = 0
    f = getattr(solver,"prfile",None)
    if f is not None:
        f.seek(0)
        lines = f
    else:
        lines = (s.encode() for s in solver.get_proof())
    with Minisat22() as v:
        ok = True
        for c in cnf:
            if ok:
                ok = v.add_clause(c,no_return=False)
        for line in chain(lines,(b"0",)):
            w = line.split()
            if not w or w[0] == b"d":
                continue
            assert w[-1] == b"0"
            c = list(map(int,w[:-1]))
            if ok and v.propagate(assumptions=[-x for x in c])[0]:
                return "UNCHECKED", steps, "non-RUP"
            steps += 1
            h.update(b" ".join(w)+b"\n")
            if not c:
                return "checked UNSAT", steps, h.hexdigest()
            if ok:
                ok = v.add_clause(c,no_return=False)

def census(model,units):
    pos = {x for x in model if x>0}
    assert all((abs(x) in pos) == (x>0) for x in units)
    B = [[False]*28 for _ in V]
    for (a,b),x in E.items():
        B[a][b] = B[b][a] = x in pos
    print("larger blue neighbors:",[[b for b in range(a+1,28) if B[a][b]]
                                    for a in V],flush=True)
    F = Rcount = C = s9 = s4 = 0
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        s9 += 1
        if not B[a][i]:
            F += not (B[i][b] or B[b][h] or B[h][c] or B[c][g] or
                      B[g][d] or B[d][f] or B[f][e])
            Rcount += not (B[a][h] or B[h][b] or B[b][g] or B[g][c] or
                           B[c][f] or B[f][d] or B[d][e])
    for a,b,c,d in combinations(V,4):
        s4 += 1
        C += B[a][b] and B[b][c] and B[c][d] and B[d][a]
    print("independent census:",s9,s4,F,Rcount,C,flush=True)
    assert (s9,s4,F,Rcount,C) == (6906900,20475,0,0,0)

for i in (18,17,16,15,14,13):
    remaining = start+245-monotonic()
    if remaining < 4:
        break
    cnf,units = branch(i)
    print("branch",i,L[i],"units",len(units),"clauses",len(cnf),flush=True)
    with Glucose4(bootstrap_with=cnf,with_proof=True) as solver:
        solver.conf_budget(950000)
        t = Timer(min(40,remaining),solver.interrupt)
        t.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            t.cancel()
            t.join()
            solver.clear_interrupt()
        print("solver",ans,"conflicts",solver.accum_stats()["conflicts"],flush=True)
        if ans is True:
            census(solver.get_model(),units)
            break
        if ans is False:
            print("proof",i,*check_proof(cnf,solver),flush=True)
        else:
            print("unresolved",i,flush=True)
```
