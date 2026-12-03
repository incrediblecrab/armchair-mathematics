```python
from hashlib import sha256
from itertools import combinations, pairwise
from threading import Timer
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

V = tuple(range(1, 22))
E = list(combinations(V, 2))
pool = IDPool()
X = {e: pool.id(('red', e)) for e in E}
D = {e: pool.id(('forward', e)) for e in E}
def edge(i, j):
    return (i, j) if i < j else (j, i)
def red(i, j):
    return X[edge(i, j)]

F = []
def atmost(xs, k):
    if len(xs) > k:
        F.extend(CardEnc.atmost(lits=xs, bound=k, vpool=pool,
                                encoding=EncType.seqcounter).clauses)

for i, j, k in combinations(V, 3):
    a, b, c = red(i,j), red(j,k), red(i,k)
    F.extend([[-a,-b,-D[i,k]], [-a,-c,D[j,k]], [-b,-c,D[i,j]]])
for i, j, k, l in combinations(V, 4):
    F.append([-red(i,j),-red(j,k),-red(k,l),-red(i,l)])

flags = []
for v in V:
    buckets = [[], []]
    for w in V:
        if w == v:
            continue
        x = red(v,w)
        d = D[v,w] if v < w else -D[w,v]
        for t, sgn in enumerate((d, -d)):
            y = pool.id(('oriented-red',v,w,t))
            buckets[t].append(y)
            F.extend([[-y,x],[-y,sgn],[-x,-sgn,y]])
    for bucket in buckets:
        atmost(bucket,6)
    flag = pool.id(('degree12',v))
    flags.append(flag)
    for bucket in buckets:
        enc = CardEnc.atleast(lits=bucket,bound=6,vpool=pool,
                              encoding=EncType.seqcounter)
        F.extend([[-flag]+c for c in enc.clauses])
atmost([-f for f in flags],12)

P = {(t,i,j):pool.id(('prefix',t,i,j)) for t in range(2,7) for i,j in E}
for i,j in E:
    x = red(i,j)
    F.append([-P[6,i,j],x])
    if i+1 < j:
        for t in range(1,6):
            h,k = (i+1,j) if t%2 else (i,j-1)
            F.append([x,P[t+1,h,k]]+([-P[t,i,j]] if t>1 else []))
        for t in range(2,7):
            h,k = (i+1,j) if t%2==0 else (i,j-1)
            F.append([-P[t,i,j],P[t,h,k]])

remaining = {e:-X[e] for e in E}
slots = []
for t in range(5):
    nxt, groups = {}, {}
    for i,j in remaining:
        groups.setdefault(j if not t%2 else i,[]).append((i,j))
    for group in groups.values():
        group.sort(reverse=bool(t%2))
        prev = None
        for e in group:
            y = remaining[e]
            if prev is None:
                prev = y
                continue
            if t==4:
                F.append([-prev,-y])
            else:
                z = pool.id(('survive',t,e))
                F.extend([[-z,prev],[-z,y],[-prev,-y,z]])
                nxt[e]=z
            u = pool.id(('occupied',t,e))
            F.extend([[-prev,u],[-y,u],[-u,prev,y]])
            prev=u
        slots.append(prev)
    remaining=nxt
assert len(slots)==90
atmost([-b for b in slots],6)
assert (pool.top, len(F)) == (11419, 34396)

q = {e:(0x2e471ebd2ff7f7f0bf8>>i)&1
     for i,e in enumerate(combinations(range(1,14),2))}
rank = [0]+[v for v in range(1,14) for _ in range(1+(v in {2,3,5,6,7,8,11,12}))]
seed = {e for e in E if q.get((rank[e[0]],rank[e[1]]),0)}
B = [red(i,j) for i,j in pairwise((7,15,8,12,9,11,10))]

def audit(R, vertices):
    c = sum((a,b) in R and (b,c) in R and (c,d) in R and (a,d) in R
            for a,b,c,d in combinations(vertices,4))
    p = sum(not any(e in R for e in ((a,g),(b,g),(b,f),(c,f),(c,h),(d,h)))
            for a,b,c,d,h,f,g in combinations(vertices,7))
    return c,p

U = [v for v in V if v!=7]
lo = sum(1<<i for i,e in enumerate(combinations(U,2)) if e in seed)
U20 = range(1,21)
R20 = {e for i,e in enumerate(combinations(U20,2)) if (lo>>i)&1}
assert audit(R20,U20)==(0,0)
print("20-vertex lex red mask",hex(lo),"counts (0,0)",flush=True)

def dimacs_line(c):
    return (' '.join(map(str,[*c,0]))+'\n').encode('ascii')

def strict_rup(formula, proof):
    # No solve call, including at the empty clause. Ignore deletions:
    # retaining a previously verified clause is sound for RUP.
    digest = sha256()
    n = 0
    with Minisat22(bootstrap_with=formula) as checker:
        for line in proof:
            if line.startswith('d'):
                continue
            words = list(map(int,line.split()))
            assert words and words[-1]==0 and 0 not in words[:-1]
            c = words[:-1]
            ok,_ = checker.propagate(assumptions=[-u for u in c])
            assert not ok, ("addition not justified by unit propagation",n,c)
            n += 1
            digest.update(dimacs_line(c))
            if not c:
                return n,digest.hexdigest()
            if checker.add_clause(c,no_return=False) is False:
                # The verified addition has already caused a level-zero
                # propagation conflict. Record the implied empty clause.
                digest.update(dimacs_line([]))
                return n+1,digest.hexdigest()
    raise AssertionError("missing root contradiction")

for b,x in enumerate(B):
    formula = F + [[x]] + [[-z] for z in B[:b]]
    with Glucose4(bootstrap_with=formula,with_proof=True) as solver:
        solver.set_phases([X[e] if e in seed else -X[e] for e in E])
        timer = Timer(45,solver.interrupt)
        timer.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            solver.clear_interrupt()
        if ans is False:
            n,h = strict_rup(formula,solver.get_proof())
            print("branch",b+1,"strictly checked UNSAT; additions including empty",n,
                  "sha256",h,flush=True)
        elif ans is True:
            model = set(solver.get_model())
            R = {e for e in E if X[e] in model}
            counts = audit(R,V)
            assert counts==(0,0)
            print("21-vertex certificate; flips",sorted(seed^R),"counts",counts,flush=True)
            break
        else:
            print("branch",b+1,"UNKNOWN",flush=True)
```
