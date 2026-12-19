```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from shutil import which
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(28)
pairs = list(combinations(V, 2))
E = {p: i for i, p in enumerate(pairs, 1)}
L = list(combinations(range(7), 2))
R = [(27-b, 27-a) for a,b in L]
nv = len(E)
base = []
T = 10**8

def fresh():
    global nv
    nv += 1
    return nv

def add(*xs):
    if T not in xs:
        base.append(tuple(x for x in xs if x != -T))

arc = {p: fresh() for p in pairs if 1 < p[1]-p[0] < 27}
for a,b,c in combinations(V,3):
    for p,x,y,sign in (((a,c),(a,b),(b,c),1),
                       ((a,b),(a,c),(b,c),-1),
                       ((b,c),(a,b),(a,c),-1)):
        if p in arc:
            add(-E[x],-E[y],sign*arc[p])

# z iff skip or (lr is red and tail).
def extend(skip, edge, tail):
    z = fresh()
    add(-skip,z)
    add(edge,-tail,z)
    add(-z,skip,-edge)
    add(-z,skip,tail)
    return z

@cache
def inside(k,l,r,d):
    # Starts at l if d=0, at r if d=1; all vertices lie in [l,r].
    if r-l+1 < k:
        return -T
    if k == 1:
        return T
    skip = inside(k,l+1,r,1) if d else inside(k,l,r-1,0)
    tail = inside(k-1,l,r-1,0) if d else inside(k-1,l+1,r,1)
    z = extend(skip,E[l,r],tail)
    if k > 2:
        add(-z,inside(k-1,l,r,d))
    return z

@cache
def outside(k,l,r,d):
    # Ends at l arriving from >=r (d=0), or at r from <=l (d=1).
    if l < 0 or r >= 28:
        return -T
    assert l < r and k >= 2
    low, high = (l+1,27-r) if d else (l,28-r)
    need_low, need_high = (k//2,(k-1)//2) if d else ((k-1)//2,k//2)
    if low < need_low or high < need_high:
        return -T
    skip = outside(k,l-1,r,1) if d else outside(k,l,r+1,0)
    tail = T if k == 2 else (
        outside(k-1,l,r+1,0) if d else outside(k-1,l-1,r,1))
    z = extend(skip,E[l,r],tail)
    if k > 2:
        add(-z,outside(k-1,l,r,d))
    return z

# Cut a forbidden path at its fifth vertex, or at either incident edge.
# Prefix bounds put every earlier vertex strictly outside the suffix.
for l,r in pairs:
    add(-outside(5,l,r,0),-inside(5,l,r-1,0))
    add(-outside(5,l,r,1),-inside(5,l+1,r,1))
    for k,j in ((4,5),(5,4)):
        add(E[l,r],-outside(k,l,r+1,0),-inside(j,l+1,r,1))
        add(E[l,r],-outside(k,l-1,r,1),-inside(j,l,r-1,0))

order = (0,8,1,7,2,6,3,5,4)
def direct(s):
    for t in (s,s[::-1]):
        p = [t[j] for j in order]
        yield tuple(E[min(a,b),max(a,b)] for a,b in zip(p,p[1:]))

for a in range(20):
    for rest in combinations(range(a+1,min(28,a+11)),8):
        base.extend(direct((a,*rest)))

extra = []
for k in (6,7):
    for inner in combinations(range(7),k):
        for outer in combinations(range(7,28),9-k):
            s = inner + outer
            extra.extend(direct(s))
            extra.extend(direct(tuple(27-j for j in reversed(s))))
cycles = [(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
          for a,b,c,d in combinations(V,4)]

def branch(i):
    units = [E[L[i]], *(-E[p] for j in range(i) for p in (L[j],R[j]))]
    fixed = set(units)
    clauses = set()
    for seq,width in ((base,8),(extra,6),(cycles,3)):
        for c in seq:
            if not any(x in fixed for x in c):
                s = tuple(sorted(x for x in c if -x not in fixed))
                if len(s) <= width:
                    clauses.add(s)
    return [[x] for x in units] + sorted(clauses,key=lambda c:(len(c),c)), units

def check(cnf, solver):
    f = solver.prfile
    f.seek(0)
    h = sha256()
    steps = 0
    with Minisat22() as v:
        ok = True
        for c in cnf:
            if ok:
                ok = v.add_clause(c,no_return=False)
        for line in chain(f,(b"0",)):
            w = line.split()
            if not w or w[0] == b"d":
                continue
            assert w[-1] == b"0"
            c = list(map(int,w[:-1]))
            if ok and v.propagate(assumptions=[-x for x in c])[0]:
                return "UNRESOLVED: non-RUP", steps
            h.update(b" ".join(w)+b"\n")
            steps += 1
            if not c:
                return "checked UNSAT", steps, h.hexdigest()
            if ok:
                ok = v.add_clause(c,no_return=False)

def census(model,units):
    pos = set(x for x in model if x > 0)
    assert all((abs(x) in pos) == (x > 0) for x in units)
    B = [[False]*28 for _ in V]
    for (a,b),x in E.items():
        B[a][b] = B[b][a] = x in pos
    print("larger blue neighbors:",[[b for b in range(a+1,28) if B[a][b]]
                                    for a in V],flush=True)
    F = G = C = s9 = s4 = 0
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        s9 += 1
        if not B[a][i]:
            F += not (B[i][b] or B[b][h] or B[h][c] or B[c][g] or
                      B[g][d] or B[d][f] or B[f][e])
            G += not (B[a][h] or B[h][b] or B[b][g] or B[g][c] or
                      B[c][f] or B[f][d] or B[d][e])
    for a,b,c,d in combinations(V,4):
        s4 += 1
        C += B[a][b] and B[b][c] and B[c][d] and B[a][d]
    print("independent census:",s9,s4,F,G,C,flush=True)
    assert (s9,s4,F,G,C) == (6906900,20475,0,0,0)

print("middle-split encoding",nv,"variables;",len(base),"base clauses;",
      "external proof checker",which("drat-trim"),flush=True)
for i in (16,15,14,13,12):
    cnf,units = branch(i)
    remaining = start+235-monotonic()
    if remaining < 8:
        break
    seconds = min(75,remaining)
    print("branch",i,L[i],"units",len(units),"clauses",len(cnf),
          "seconds",round(seconds,1),flush=True)
    with Glucose4(bootstrap_with=cnf,with_proof=True) as solver:
        timer = Timer(seconds,solver.interrupt)
        timer.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            solver.clear_interrupt()
        print("solver",ans,"conflicts",solver.accum_stats()["conflicts"],flush=True)
        if ans is True:
            census(solver.get_model(),units)
            break
        if ans is False:
            print("branch",i,*check(cnf,solver),flush=True)
        else:
            print("branch",i,"unresolved",flush=True)
```
