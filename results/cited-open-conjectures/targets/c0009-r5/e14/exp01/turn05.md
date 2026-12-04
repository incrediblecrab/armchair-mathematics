```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()

def solve(s, seconds):
    timer = Timer(seconds, s.interrupt)
    timer.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def rup(cnf, solver):
    f = solver.prfile
    f.seek(0)
    h = sha256()
    steps = 0
    with Minisat22() as v:
        ok = True
        for c in cnf:
            if ok:
                ok = v.add_clause(c, no_return=False)
        for line in chain(f, (b"0",)):
            w = line.split()
            if not w or w[0] == b"d":
                continue
            assert w[-1] == b"0"
            c = list(map(int, w[:-1]))
            if ok and v.propagate(assumptions=[-x for x in c])[0]:
                return False, steps, "non-RUP"
            steps += 1
            h.update(b" ".join(w) + b"\n")
            if not c:
                return True, steps, h.hexdigest()
            if ok:
                ok = v.add_clause(c, no_return=False)

def rank(k):
    return [j//2 if j%2 == 0 else k-1-j//2 for j in range(k)]

def direct(s, D):
    q = [s[j] for j in rank(len(s))]
    return tuple(D[min(a,b), max(a,b)] for a,b in zip(q, q[1:]))

# Independently certify the ordered local implications used for propagation.
# Only forward is forbidden here: reflection then gives the same threshold
# for a prescribed reverse orientation, not just for their disjunction.
bounds = {}
for k,m in ((2,4),(3,7),(4,11),(5,14),(6,18)):
    vs = range(m)
    D = {p:j for j,p in enumerate(combinations(vs,2),1)}
    cs = [direct(s,D) for s in combinations(vs,k)]
    cs.extend((-D[a,b],-D[b,c],-D[c,d],-D[a,d])
              for a,b,c,d in combinations(vs,4))
    with Glucose4(bootstrap_with=cs, with_proof=True) as s:
        ans = solve(s,8)
        if ans is False:
            ok,steps,h = rup(cs,s)
            print("local ordered bound",k,m,"RUP",ok,steps,h,flush=True)
            if ok:
                bounds[k] = m
        else:
            print("local bound not used",k,m,ans,flush=True)

n = 28
V = range(n)
pairs = list(combinations(V,2))
E = {p:j for j,p in enumerate(pairs,1)}
L = list(combinations(range(7),2))
R = [(27-b,27-a) for a,b in L]
directs = set()
for k in (6,7):
    for inner in combinations(range(7),k):
        for outer in combinations(range(7,28),9-k):
            s = inner + outer
            for t in (s, tuple(27-j for j in reversed(s))):
                directs.update((direct(t,E),direct(t[::-1],E)))

def instance(i):
    units = [E[L[i]], *(-E[p] for j in range(i) for p in (L[j],R[j]))]
    fixed = set(units)
    T = 10**8
    nv = len(E)
    cs = set()
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def add(*c, width=100):
        if T in c or any(x in fixed for x in c):
            return
        t = tuple(sorted(x for x in c if x != -T and -x not in fixed))
        if len(t) <= width:
            cs.add(t)
    def edge(v,w):
        return E[min(v,w),max(v,w)]

    arc = {p:fresh() for p in pairs if 1 < p[1]-p[0] < 27}
    for a,b,c in combinations(V,3):
        for p,x,y,sgn in (((a,c),(a,b),(b,c),1),
                           ((a,b),(a,c),(b,c),-1),
                           ((b,c),(a,b),(a,c),-1)):
            if p in arc:
                add(-E[x],-E[y],sgn*arc[p])
    @cache
    def path(k,l,r,d):
        if r-l+1 < k:
            return -T
        if k == 1:
            return T
        z = fresh()
        skip = path(k,l+1,r,1) if d else path(k,l,r-1,0)
        tail = path(k-1,l,r-1,0) if d else path(k-1,l+1,r,1)
        e = E[l,r]
        add(-skip,z)
        add(e,-tail,z)
        add(-z,skip,-e)
        add(-z,skip,tail)
        if k > 2:
            add(-z,path(k-1,l,r,d))
        return z
    for l,r in pairs:
        if r-l >= 8:
            add(E[l,r],-path(8,l+1,r,1))
            add(E[l,r],-path(8,l,r-1,0))
    for c in directs:
        add(*c,width=6)
    for a,b,c,d in combinations(V,4):
        add(-E[a,b],-E[b,c],-E[c,d],-E[a,d],width=3)
    for a in range(20):
        for rest in combinations(range(a+1,min(n,a+11)),8):
            t = (a,*rest)
            add(*direct(t,E))
            add(*direct(t[::-1],E))

    @cache
    def count(seq,k):
        if k <= 0:
            return T
        if len(seq) < k:
            return -T
        if len(seq) == 1:
            return seq[0]
        u = count(seq[:-1],k)
        if -seq[-1] in fixed:
            return u
        v = count(seq[:-1],k-1)
        if seq[-1] in fixed:
            return v
        z = fresh()
        add(-u,z)
        add(-v,-seq[-1],z)
        return z

    before = len(cs)
    for k,m in bounds.items():
        for l in range(n-m+1):
            r = l+m-1
            add(*(path(k,x,r,0) for x in range(l,r-k+2)))
            add(*(path(k,l,x,1) for x in range(l+k-1,r+1)))
    for v in V:
        for step in (1,-1):
            ws = tuple(range(v+step, n if step==1 else -1, step))
            red = tuple(-edge(v,w) for w in ws)
            for k,m in bounds.items():
                for j in range(m,len(ws)+1):
                    w = ws[j-1]
                    # Any m red neighbors on this side contain the
                    # prescribed tail, which can be prefixed by v.
                    add(-count(red[:j],m),path(k+1,min(v,w),max(v,w),int(step<0)))
    jumps = len(cs)-before
    before = len(cs)

    for v in V:
        groups = [[],[]]
        for w in V:
            if w == v:
                continue
            e = edge(v,w)
            if -e in fixed:
                continue
            p = (min(v,w),max(v,w))
            if p in arc:
                incoming = arc[p] if v<w else -arc[p]
            else:
                incoming = T if (w-v)%n == n-1 else -T
            for g,lit in enumerate((-incoming,incoming)):
                if lit == -T:
                    continue
                if lit == T:
                    groups[g].append(e)
                else:
                    z = fresh()
                    add(-e,-lit,z)
                    groups[g].append(z)
        # In cyclic order from v, a blue edge between two blue neighbors
        # forces the earlier neighbor's arc flag false and the later one's
        # true. Each flag class is therefore a red clique of size <= 8.
        for group in groups:
            add(-count(tuple(group),9))
    return [[x] for x in units]+sorted(cs,key=lambda c:(len(c),c)),units,nv,jumps,len(cs)-before

def census(model,units):
    pos = {x for x in model if x>0}
    assert all((abs(x) in pos)==(x>0) for x in units)
    B = [[False]*n for _ in V]
    for (a,b),x in E.items():
        B[a][b] = B[b][a] = x in pos
    print("larger blue neighbors:",[[b for b in range(a+1,n) if B[a][b]]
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
    print("independent census",s9,s4,F,G,C,flush=True)
    assert (s9,s4,F,G,C)==(6906900,20475,0,0,0)

for i in (16,15,5,14):
    cs,units,nv,jumps,caps = instance(i)
    limit = min(66,start+232-monotonic())
    if limit < 5:
        break
    print("branch",i,L[i],"variables",nv,"clauses",len(cs),
          "jump clauses",jumps,"clique-cap clauses",caps,flush=True)
    with Glucose4(bootstrap_with=cs,with_proof=True) as s:
        ans = solve(s,limit)
        print("solver",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is True:
            census(s.get_model(),units)
            break
        if ans is False:
            print("branch proof",i,*rup(cs,s),flush=True)
        else:
            print("branch",i,"unresolved",flush=True)
```
