```python
from itertools import combinations
from collections import Counter, defaultdict
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

n = 16
V = range(n)
F = (1 << n) - 1
B = {(u,(u+d)%n) for u in V for d in (-1,1)}
E = sorted((u,v) for u in V for v in V if u!=v and (u,v) not in B)
def bits(z):
    while z:
        a = z & -z
        yield a.bit_length()-1
        z ^= a
def rot(x,d):
    return ((x<<d)|(x>>(n-d))) & F

zero, single = [], defaultdict(list)
for a,b in combinations(V,2):
    alive = F ^ (1<<a) ^ (1<<b)
    x = (alive-1)&alive
    while x:
        y = alive^x
        f,g = rot(x,1)&y,rot(x,n-1)&y
        crossings = f.bit_count()+g.bit_count()
        if crossings==0:
            zero.append((x,y))
        elif crossings==1 and min(x.bit_count(),y.bit_count())>=2:
            v = (f|g).bit_length()-1
            single[(v+(-1 if f else 1))%n,v].append((x,y))
        x = (x-1)&alive
assert len(zero)==208 and set(single)==B and all(len(z)==143 for z in single.values())

owner = {}
for tail in combinations(V,8):
    T = sum(1<<u for u in tail)
    if T in owner: continue
    r = sum(1<<((-u)%n) for u in tail)
    for x in (T,r,F^T,F^r):
        for d in V:
            owner[rot(x,d)] = T
weights = Counter(owner.values())
assert len(weights)==257 and len(owner)==12870
def heavy(T):
    return sorted((u,v) for u,v in B if T>>u&1 and not (T>>v&1))

def problem(T):
    H = F^T
    C = []
    top = 0
    def var():
        nonlocal top
        top += 1
        return top
    p = {e:var() for e in E}
    m = {e:var() for e in E if T>>e[0]&1 and H>>e[1]&1}
    def one(xs):
        C.append(xs)
        C.extend([-i,-j] for i,j in combinations(xs,2))
    for u in V:
        one([i for (v,w),i in p.items() if v==u])
        one([i for (v,w),i in p.items() if w==u])
        one([i for e,i in m.items() if u in e])
    C.extend([-p[e],-m[e]] for e in m)
    cache = {}
    def row(D,u,y):
        xs = tuple(D[u,v] for v in bits(y) if (u,v) in D)
        if len(xs)<2: return xs[0] if xs else 0
        if xs not in cache:
            r = cache[xs] = var()
            C.extend([-i,r] for i in xs)
            C.append([-r,*xs])
        return cache[xs]
    def rows(D,x,y):
        return [r for u in bits(x) if (r:=row(D,u,y))]
    dom = {e:[] for e in m}
    for x,y in zero:
        pr,mr = rows(p,x,y),rows(m,x,y)
        C.append(pr+mr)
        if min(x.bit_count(),y.bit_count())<2: continue
        if (x&T).bit_count()+(y&H).bit_count()>9: continue
        es = [e for e in m if x>>e[0]&1 and y>>e[1]&1]
        if not es: continue
        w = var()
        C.extend([-w,-r] for r in pr)
        C.extend([-w,-i,-j] for i,j in combinations(mr,2))
        for e in es: dom[e].append(w)
    for e,i in m.items(): C.append([-i,*dom[e]])
    for e in heavy(T):
        ws = []
        for x,y in single[e]:
            if (x&T).bit_count()+(y&H).bit_count()>8: continue
            w = var()
            ws.append(w)
            C.extend([-w,-r] for r in rows(p,x,y)+rows(m,x,y))
        C.append(ws)
    return C

def rup(C,proof):
    # Different solver, no search: negate each claimed clause and demand
    # a unit-propagation conflict using only input and prior verified clauses.
    # Ignoring proof deletions is sound for RUP.
    cnt = 0
    empty = False
    dig = sha256()
    with Solver(name='m22',bootstrap_with=C) as check:
        for line in proof+['0']:
            if line.startswith('d'): continue
            a = list(map(int,line.split()))
            assert a.pop()==0
            ok,_ = check.propagate(assumptions=[-i for i in a])
            if ok:
                return False,cnt,dig.hexdigest()
            cnt += 1
            dig.update((line.strip()+'\n').encode())
            if not a:
                empty = True
                break
            check.add_clause(a)
    return empty,cnt,dig.hexdigest()

started = monotonic()
done = Counter()
labeled = steps = 0
remaining = []
digest = sha256()
previous = None
for T in sorted(weights,key=lambda x:(len(heavy(x)),x)):
    h = len(heavy(T))
    if h!=previous and previous is not None:
        print("through",previous,"cycle-heavy arcs:",sorted(done.items()),
              "RUP additions",steps,"elapsed",round(monotonic()-started,1),flush=True)
    previous = h
    if monotonic()-started>245:
        remaining.append((hex(T),"time"))
        continue
    C = problem(T)
    with Solver(name='g4',bootstrap_with=C,with_proof=True) as solve:
        solve.conf_budget(60000)
        res = solve.solve_limited(expect_interrupt=False)
        if res is not False:
            remaining.append((hex(T),str(res)))
            if res:
                print("weak SAT mask",hex(T),flush=True)
            continue
        proof = solve.get_proof() or []
    checked,k,d = rup(C,proof)
    if not checked:
        remaining.append((hex(T),"non-RUP at "+str(k)))
        continue
    digest.update(f"{T:04x} {k} {d}\n".encode())
    steps += k
    done[h] += 1
    labeled += weights[T]
print("weak UNSAT, independently RUP-checked",sorted(done.items()),
      "orbits",sum(done.values()),"labeled tail masks",labeled,
      "RUP additions",steps,"aggregate SHA256",digest.hexdigest(),
      "remaining",remaining,"elapsed",round(monotonic()-started,1),flush=True)
```
