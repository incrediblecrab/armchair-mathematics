```python
from itertools import combinations, permutations, product
from time import monotonic
from pysat.formula import IDPool
from pysat.card import ITotalizer
from pysat.solvers import Solver, NoSuchSolverError

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def minimal(ms):
    ans = []
    for m in sorted(set(ms), key=lambda t:(t.bit_count(),t)):
        if not any((c&m)==c for c in ans):
            ans.append(m)
    return ans

F = [(0,2,4),(0,3,5),(1,2,5)]
I = [(6,7,8),(9,10,11),(12,13,14)]
n = 15
U = (1<<n)-1
A = set()
for pairs in [[(0,1),(2,3),(4,5)]]+[list(zip(f,b)) for f,b in zip(F,I)]:
    for P,Q in combinations(pairs,2):
        for u,v in product(P,Q):
            A.update([(u,v),(v,u)])
A = sorted(A)
M = len(A)
idx = {a:i for i,a in enumerate(A)}
H = [sum(1<<v for u,v in A if u==x) for x in range(n)]
grp = [[i for i,(u,v) in enumerate(A) if max(u,v)<6]]
grp += [[i for i,(u,v) in enumerate(A) if u in b or v in b] for b in I]
assert [len(g) for g in grp]==[24,18,18,18]
Slist = [sum(1<<v for v in t) for d in range(3) for t in combinations(range(n),d)]
bad = [sum(1<<u for u in range(n) if (H[u]&~Y).bit_count()<3) for Y in range(1<<n)]
crosses = set()
options = [set() for _ in A]
for s in Slist:
    if s.bit_count()!=2:
        continue
    L = U^s
    X = (L-1)&L
    while X:
        Y = L^X
        if not (bad[Y]&X or bad[X]&Y):
            m = sum(1<<idx[u,v] for u in bits(X) for v in bits(H[u]&Y))
            crosses.add(m)
            for i in bits(m):
                options[i].add(m^(1<<i))
        X = (X-1)&L
cuts = minimal(crosses)
opts = [[m for m in minimal(ms) if not any((c&m)==c for c in cuts)] for ms in options]
inner = [[idx[u,v] for u,v in permutations(b,2)] for b in I]
print("15-vertex host: degree-feasible prime connectivity cuts",len(cuts),
      "feasible sole-exit alternatives for six internal arcs per cap",
      [[len(opts[i]) for i in g] for g in inner],flush=True)

pool = IDPool()
a = [pool.id() for _ in A]
co = [pool.id() for _ in A]
ho,hi = [[pool.id() for _ in H] for _ in range(2)]
cnf = []
for v in range(n):
    for col,h in [(0,ho[v]),(1,hi[v])]:
        l = [a[i] for i,e in enumerate(A) if e[col]==v]
        cnf.extend(list(t) for t in combinations(l,len(l)-2))
        cnf.extend([-h,*t] for t in combinations(l,len(l)-3))
        cnf.extend([h,*(-x for x in t)] for t in combinations(l,4))
    cnf.append([ho[v],hi[v]])
shared = {}
for i,(u,v) in enumerate(A):
    for x in [a[i],ho[u],hi[v]]:
        cnf.append([-co[i],x])
    l = []
    for m in opts[i]:
        if m not in shared:
            shared[m] = pool.id()
            cnf.extend([-shared[m],-a[j]] for j in bits(m))
        l.append(shared[m])
    cnf.append([-a[i],-ho[u],-hi[v],co[i],*l])
for f,b in zip(F,I):
    l = []
    for p in f:
        for x,z in permutations([x for x in b if (x,p) in idx]):
            for e,d in [((x,p),(z,p)),((p,x),(p,z))]:
                t = pool.id()
                l.append(t)
                cnf.extend([[-t,lit] for lit in (a[idx[e]],-a[idx[d]],ho[e[0]],hi[e[1]])])
    cnf.append(l)
for name in ['cadical195','glucose4','m22']:
    try:
        sol = Solver(name=name,bootstrap_with=cnf)
        break
    except NoSuchSolverError:
        pass
print("solver", name,flush=True)
objs = []
def total(lits):
    t = ITotalizer(lits=lits,ubound=len(lits),top_id=pool.top)
    pool.top = t.top_id
    sol.append_formula(t.cnf.clauses)
    objs.append(t)
    return t.rhs

rhs = [total([co[i] for i in g]) for g in grp]
installed = set()
def rows(mask):
    return [sum(1<<v for u,v in (A[i] for i in bits(mask)) if u==x) for x in range(n)]
def reach(R,L):
    seen = todo = L & -L
    while todo:
        b = todo & -todo
        todo ^= b
        z = R[b.bit_length()-1]&L&~seen
        todo |= z
        seen |= z
    return seen

best = [22,None]
def verify(mask,tag):
    row = rows(mask)
    rev = [sum(1<<u for u in range(n) if row[u]>>v&1) for v in range(n)]
    assert all(min(x.bit_count(),y.bit_count())>=3 and max(x.bit_count(),y.bit_count())>=4
               for x,y in zip(row,rev))
    assert all(reach(R,U^s)==U^s for s in Slist for R in [row,rev])
    heavy = {i for i in bits(mask) if row[A[i][0]].bit_count()>3 and rev[A[i][1]].bit_count()>3}
    direct = [{idx[e] for p in f for x,z in permutations([x for x in b if (x,p) in idx])
               for e,d in [((x,p),(z,p)),((p,x),(p,z))]
               if idx[e] in heavy and not mask>>idx[d]&1} for f,b in zip(F,I)]
    assert all(direct)
    W = {}
    un,du = [0]*(1<<n),[0]*(1<<n)
    for X in range(1,1<<n):
        b = X&-X
        T = X^b
        r = row[b.bit_length()-1]
        un[X] = un[T]|r
        du[X] = du[T]|(un[T]&r)
        if X.bit_count()<=n-3:
            N = un[X]&~X
            assert N.bit_count()>=3
            if N.bit_count()==3:
                for v in bits(N&~du[X]):
                    t, = bits(rev[v]&X)
                    W.setdefault(idx[t,v],(N^(1<<v),X))
    rem = set(bits(mask))-W.keys()
    assert rem<=heavy and set.union(*direct)<=W.keys()
    rn = [len(rem&set(g)) for g in grp]
    print(tag,"SAT removable core/caps",rn,"total",len(rem),flush=True)
    if len(rem)<best[0]:
        best[:] = [len(rem),row]
        print("best masks",row,"arcs",mask.bit_count(),"heavy",len(heavy),
              "direct",[[A[i] for i in sorted(d)] for d in direct],
              "other heavy certs (arc,S,X)",[(A[i],*W[i]) for i in sorted(heavy&W.keys()-set.union(*direct))],
              "removable",[A[i] for i in sorted(rem)],flush=True)
    if not rem:
        print("FULL CERTIFICATE",[(A[i],*W[i]) for i in sorted(W)],flush=True)
    return rn

def attempt(tag,assumptions,seconds):
    deadline = monotonic()+seconds
    while monotonic()<deadline:
        sol.conf_budget(1800)
        r = sol.solve_limited(assumptions=assumptions)
        if r is None:
            continue
        if r is False:
            print(tag,"UNSAT; installed connectivity cuts",len(installed),flush=True)
            return "unsat"
        pos = set(sol.get_model())
        mask = sum(1<<i for i in range(M) if a[i] in pos)
        violated = {c for c in cuts if not c&mask}
        if violated:
            assert installed.isdisjoint(violated)
            for c in sorted(violated):
                sol.add_clause([a[i] for i in bits(c)])
            installed.update(violated)
        else:
            return verify(mask,tag)
    print(tag,"UNKNOWN",flush=True)
    return "unknown"

# The central signed-coordinate automorphisms act as S3 on the three faces.
autos = []
for pp in permutations(range(3)):
    for flip in product(range(2),repeat=3):
        mp = {2*j+h:2*pp[j]+(h^flip[j]) for j in range(3) for h in range(2)}
        im = [frozenset(mp[x] for x in f) for f in F]
        fs = list(map(frozenset,F))
        if set(im)!=set(fs):
            continue
        for f,b,k in zip(F,I,map(fs.index,im)):
            for x,y in zip(f,b):
                mp[y] = I[k][F[k].index(mp[x])]
        autos.append(mp)
assert len(autos)==6 and len({frozenset(m[v] for v in F[0]) for m in autos})==3

# Prove lower bounds on disjoint groups before using any symmetry breaking.
lb = []
for j in [0,1]:
    low = 0
    for t in range(10):
        r = attempt("group %d bound %d"%(j,t),[-rhs[j][t]],6)
        if r=="unsat":
            low = t+1
        else:
            break
    lb.append(low)
base = [lb[0],lb[1],lb[1],lb[1]]
print("certified additive lower bounds",base,flush=True)
# Lex least arc string under signed-coordinate automorphisms and reversal.
for mp in autos:
    for revflag in range(2):
        seq = []
        for u,v in A:
            x,y = mp[u],mp[v]
            seq.append(a[idx[(y,x) if revflag else (x,y)]])
        prev = None
        for x,y in zip(a,seq):
            if x==y:
                continue
            pre = [] if prev is None else [-prev]
            sol.add_clause(pre+[-x,y])
            z = pool.id()
            sol.add_clause(pre+[x,y,z])
            sol.add_clause(pre+[-x,-y,z])
            prev = z
extra = total([v for j in range(4) for v in rhs[j][base[j]:]])
low = sum(base)
# Start from the independently verified 21-removable model in the first run.
seed = [2432,24632,4368,2562,70,9736,404,337,193,3080,2593,1545,24612,20514,12294]
verify(sum(1<<i for i,(u,v) in enumerate(A) if seed[u]>>v&1),"previous seed")
deadline = monotonic()+166
while low<best[0] and monotonic()<deadline:
    mid = (low+best[0]-1)//2
    r = attempt("global bound %d"%mid,[-extra[mid-sum(base)]],min(43,deadline-monotonic()))
    if r=="unknown":
        if mid+1<best[0] and monotonic()<deadline:
            t = best[0]-1
            r = attempt("upper refinement %d"%t,[-extra[t-sum(base)]],min(28,deadline-monotonic()))
            if r=="unsat":
                low = t+1
            if not isinstance(r,list):
                break
        else:
            break
    elif r=="unsat":
        low = mid+1
    else:
        assert sum(r)<=mid
print("final 15-vertex optimum interval",low,best[0],"best masks",best[1],flush=True)
sol.delete()
for t in objs:
    t.delete()
```
