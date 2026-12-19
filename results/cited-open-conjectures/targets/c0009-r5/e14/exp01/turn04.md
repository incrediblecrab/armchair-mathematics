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
E = {p:i for i,p in enumerate(pairs,1)}
L = list(combinations(range(7),2))
R = [(27-b,27-a) for a,b in L]
order = (0,8,1,7,2,6,3,5,4)
def edge(x,y):
    return E[min(x,y),max(x,y)]

def direct(s):
    for t in (s,s[::-1]):
        p = [t[j] for j in order]
        yield tuple(edge(a,b) for a,b in zip(p,p[1:]))

extra = []
for k in (6,7):
    for inner in combinations(range(7),k):
        for outer in combinations(range(7,28),9-k):
            s = inner+outer
            extra.extend(direct(s))
            extra.extend(direct(tuple(27-v for v in reversed(s))))

def instance(i):
    units = [E[L[i]], *(-E[p] for j in range(i) for p in (L[j],R[j]))]
    fixed = set(units)
    top = 10**8
    nv = len(E)
    cs = set()
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def add(*c, width=100):
        if top in c or any(x in fixed for x in c):
            return
        s = tuple(sorted(x for x in c if x != -top and -x not in fixed))
        if len(s) <= width:
            cs.add(s)

    arc = {p:fresh() for p in pairs if 1<p[1]-p[0]<27}
    for a,b,c in combinations(V,3):
        for p,x,y,sgn in (((a,c),(a,b),(b,c),1),
                           ((a,b),(a,c),(b,c),-1),
                           ((b,c),(a,b),(a,c),-1)):
            if p in arc:
                add(-E[x],-E[y],sgn*arc[p])
    @cache
    def path(k,l,r,d):
        if r-l+1 < k:
            return -top
        if k == 1:
            return top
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
    for a,b in pairs:
        if b-a >= 8:
            add(E[a,b],-path(8,a+1,b,1))
            add(E[a,b],-path(8,a,b-1,0))
    for a in range(20):
        for s in combinations(range(a+1,min(28,a+11)),8):
            for c in direct((a,*s)):
                add(*c)
    for c in extra:
        add(*c,width=6)
    for a,b,c,d in combinations(V,4):
        add(-E[a,b],-E[b,c],-E[c,d],-E[a,d],width=3)

    # Given blue xy, two separated sets of its endpoints' blue neighbors
    # are joined entirely in red if each cross edge would close a blue C4.
    # Within either set, there is no increasing blue P3: it too would
    # close a C4 with the pivot. Thus it partitions into two red cliques
    # by longest increasing blue path ending at each vertex.
    #
    # If the sets have sizes p and >=17-3p, take p vertices of the small
    # set and the p outermost of the large set. Alternate, starting in
    # the large set. The remaining >=17-4p vertices of the large set
    # contain a red clique of size 9-2p; append it in alternating order.
    # The result is a red P9 in one of the two allowed orientations.
    @cache
    def count(seq,k):
        if k == 0:
            return top
        if len(seq) < k:
            return -top
        if len(seq) == 1:
            return seq[0]
        u = count(seq[:-1],k)
        v = count(seq[:-1],k-1)
        z = fresh()
        add(-u,z)
        add(-v,-seq[-1],z)
        return z

    @cache
    def pool(x,lo,hi):
        # Extend counters from a common boundary. Fold the branch units.
        vs = range(lo,hi+1)
        if hi == 27 or (hi == x-1 and lo != 0):
            vs = reversed(vs)
        seq = tuple(edge(x,v) for v in vs)
        return tuple(v for v in seq if v not in fixed and -v not in fixed), sum(v in fixed for v in seq)

    def cut(e,A,B):
        a,na = pool(*A)
        b,nb = pool(*B)
        for p in (1,2,3,4):
            q = 17-3*p
            for u,v in ((p,q),(q,p)):
                if u <= na+len(a) and v <= nb+len(b):
                    add(-e,-count(a,max(0,u-na)),-count(b,max(0,v-nb)))

    before = len(cs)
    for x,y in pairs:
        if x >= 7 and y < 21:
            continue
        e = E[x,y]
        if -e in fixed:
            continue
        cut(e,(x,0,x-1),(y,y+1,27))
        for t in range(27):
            if t < x:
                cut(e,(y,0,t),(x,t+1,x-1))
            elif t < y:
                cut(e,(x,x+1,t),(y,t+1,y-1))
            else:
                cut(e,(y,y+1,t),(x,t+1,27))
    return [[x] for x in units]+sorted(cs,key=lambda c:(len(c),c)),units,nv,len(cs)-before

def check(cnf,solver):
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
                return "UNRESOLVED: non-RUP",steps
            steps += 1
            h.update(b" ".join(w)+b"\n")
            if not c:
                return "checked UNSAT",steps,h.hexdigest()
            if ok:
                ok = v.add_clause(c,no_return=False)

def census(model,units):
    pos = {x for x in model if x>0}
    assert all((abs(x) in pos)==(x>0) for x in units)
    B = [[False]*28 for _ in V]
    for (a,b),v in E.items():
        B[a][b] = B[b][a] = v in pos
    print("larger blue neighbors:",[[b for b in range(a+1,28) if B[a][b]] for a in V],flush=True)
    F = G = C = s9 = s4 = 0
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        s9 += 1
        if not B[a][i]:
            F += not (B[i][b] or B[b][h] or B[h][c] or B[c][g] or B[g][d] or B[d][f] or B[f][e])
            G += not (B[a][h] or B[h][b] or B[b][g] or B[g][c] or B[c][f] or B[f][d] or B[d][e])
    for a,b,c,d in combinations(V,4):
        s4 += 1
        C += B[a][b] and B[b][c] and B[c][d] and B[d][a]
    print("independent census",s9,s4,F,G,C,flush=True)
    assert (s9,s4,F,G,C)==(6906900,20475,0,0,0)

for i in (16,15,14,13):
    cnf,units,nv,new = instance(i)
    limit = min(90,start+225-monotonic())
    if limit < 8:
        break
    print("branch",i,L[i],"variables",nv,"clauses",len(cnf),"new cut/counter clauses",new,flush=True)
    with Glucose4(bootstrap_with=cnf,with_proof=True) as s:
        timer = Timer(limit,s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        print("solver",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is True:
            census(s.get_model(),units)
            break
        if ans is False:
            print("branch",i,*check(cnf,s),flush=True)
        else:
            print("branch",i,"unresolved",flush=True)
```
