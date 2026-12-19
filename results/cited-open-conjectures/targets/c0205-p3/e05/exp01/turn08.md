```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Last b=12 excess profile: no doubly slack vertex, excess 6, q=3
# internal tight-tail -> tight-head arcs. The two banks each have size
# six. A 3-edge simple bipartite graph of matching number >=2 has just
# four shapes up to independent row/column labels (including transpose).
SHAPES = {
    "matching": {(1,1),(2,2),(3,3)},
    "fork-out": {(1,1),(1,2),(2,3)},
    "fork-in": {(1,1),(2,1),(3,2)},
    "path": {(1,1),(1,2),(2,1)},
}

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def certify(a):
    b = len(a)-1
    g = [0]*(2*b)
    for x,row in enumerate(a):
        for y in bits(row):
            if x == 0:
                g[b+y-1] |= 1 << (y-1)
            elif y == 0:
                g[x-1] |= 1 << (b+x-1)
            else:
                g[x-1] |= 1 << (y-1)
                g[b+y-1] |= 1 << (b+x-1)
    for rows,rooted in ((a,True),(g,False)):
        n = len(rows)
        full = (1<<n)-1
        rev = [sum(1<<x for x in range(n) if rows[x]>>j&1) for j in range(n)]
        deg = [(i.bit_count(),o.bit_count()) for i,o in zip(rev,rows)]
        assert all(min(d)>=3 for d in deg)
        assert [x for x,d in enumerate(deg) if d==(3,3)] == ([0] if rooted else [])
        assert not any(z&((1<<x)|~full) for x,z in enumerate(rows))
        ds = [(S,full ^ sum(1<<i for i in S)) for k in range(3)
              for S in combinations(range(n),k)]
        def reach(M,x,K):
            f = seen = 1<<x
            while f:
                ns = 0
                for i in bits(f):
                    ns |= M[i]
                f = ns&K&~seen
                seen |= f
            return seen
        for S,K in ds:
            x = (K&-K).bit_length()-1
            assert reach(rows,x,K)==reach(rev,x,K)==K
        wit = {}
        for x,row in enumerate(rows):
            for y in bits(row):
                if rooted and min(deg[x][1],deg[y][0])==3:
                    continue
                z = rows.copy()
                z[x] ^= 1<<y
                for S,K in ds:
                    if x in S or y in S or (rooted and 0 in S):
                        continue
                    if not reach(z,x,K)&(1<<y):
                        wit[x,y] = S
                        break
                else:
                    raise AssertionError(("missing blocker",rooted,x,y))
        if not rooted:
            print("HIT: rooted masks",a)
            print("Splice adjacency, indexed from zero",[list(bits(z)) for z in rows])
            print("Degree pairs (in,out)",deg)
            print("Strong, deletion sets in size-then-lexicographic order:","1"*len(ds))
            print("Removed arc = failed ordered pair; blockers",wit,flush=True)

def branch(shape,t,u,seconds):
    n = 13
    V = list(range(n))
    T,H = V[1:7],V[7:]
    E = SHAPES[shape]
    P,Q = set(H[:3-t]),set(H[:3-u])
    m = len(P)+len(Q)
    h = 12-m
    waste_limit = 96-9*h
    assert waste_limit>=0
    pool = IDPool()
    var = pool.id
    A = [[var() for j in V] for i in V]
    AT = list(map(list,zip(*A)))
    fixed = {(0,0):True}
    fixed.update({(i,0):i in P for i in H})
    fixed.update({(0,j):j in Q for j in H})
    fixed.update({(i,j):(i,j) in E for i in T for j in T})
    cnf = [[A[i][j] if val else -A[i][j]] for (i,j),val in fixed.items()]
    add = cnf.append
    def card(lits,k,lower=False,guard=()):
        ls = list(lits)
        if (lower and k<=0) or (not lower and k>=len(ls)):
            return
        if (lower and k>len(ls)) or (not lower and k<0):
            add(list(guard))
            return
        fn = CardEnc.atleast if lower else CardEnc.atmost
        for clause in fn(lits=ls,bound=k,vpool=pool).clauses:
            add(list(guard)+clause)
    def exact(ls,k):
        ls = list(ls)
        card(ls,k)
        card(ls,k,True)
    def amo(ls):
        for x,y in combinations(ls,2):
            add([-x,-y])

    for lines,k in ((A,t),(AT,u)):
        exact((lines[i][0] for i in T),k)
        for i in T+H:
            exact(lines[i],4 if i in T else 5)
    exact((A[i][j] for i in H for j in H),h)

    # Deleting a two-vertex cover of E leaves neither direct crossing.
    # A tight row must still enter the root, and the root must still enter
    # a tight column. Actual tight row and column banks are disjoint.
    for cut in combinations([(0,i) for i in T]+[(1,j) for j in T],2):
        if all((0,i) in cut or (1,j) in cut for i,j in E):
            add([A[i][0] for i in T if (0,i) not in cut])
            add([A[0][j] for j in T if (1,j) not in cut])

    # All symmetry inequalities use the same row-major order.
    def sym(ri=None,cj=None):
        rows,cols = V.copy(),V.copy()
        for perm,pair in ((rows,ri),(cols,cj)):
            if pair:
                i,j = pair
                perm[i],perm[j] = j,i
        used,pre = set(),[]
        for i in V:
            for j in V:
                x,y = A[i][j],A[rows[i]][cols[j]]
                if (i,j) in fixed or x==y or (y,x) in used:
                    continue
                used.add((x,y))
                add(pre+[x,-y])
                z = var()
                add(pre+[x,y,z])
                add(pre+[-x,-y,z])
                pre = [-z]
    for side,marks in ((0,P),(1,Q)):
        groups = {}
        for i in T:
            pat = tuple((i,j) in E if side==0 else (j,i) in E for j in T)
            groups.setdefault(pat,[]).append(i)
        for group in list(groups.values())+[sorted(marks),sorted(set(H)-marks)]:
            for i,j in zip(group,group[1:]):
                sym((i,j),None) if side==0 else sym(None,(i,j))
    if shape=="matching":
        sym((1,2),(1,2))
        sym((2,3),(2,3))

    # A degree-five augmented row with a two-row shore must contain the
    # other row, which has size four. Three rows in five columns violate
    # expansion, so one degree-five row admits at most one such partner.
    contains = []
    for lines in (A,AT):
        sub = {}
        for i in H:
            for k in [0]+T:
                z = sub[k,i] = var()
                for j in V:
                    add([-z,-lines[k][j],lines[i][j]])
            amo([sub[k,i] for k in [0]+T])
        contains.append(sub)
    L,R = {},{}
    for i in H:
        for j in H:
            e = A[i][j]
            l = L[i,j] = [var() for _ in V]
            r = R[i,j] = [var() for _ in V]
            for z in l+r:
                add([-z,e])
            add([-e,l[i]])
            add([-e,r[j]])
            add([-e,l[0],r[0]])
            card(l+r,11,True,[-e])
            card(l+r,11)
            for x in V:
                for y in V:
                    if (x,y)==(i,j) or fixed.get((x,y)) is False:
                        continue
                    add([-l[x],-r[y]]+([] if (x,y) in fixed else [-A[x][y]]))
            for lines,shore,k,y,sub in (
                (A,l,i,j,contains[0]),(AT,r,j,i,contains[1])
            ):
                large = var()
                card([shore[x] for x in V if x!=k],2,True,[-large])
                choices = []
                for x in [0]+T:
                    z = var()
                    choices.append(z)
                    add([-z,sub[x,k]])
                    add([-z,shore[x]])
                    add([-z,-lines[x][y]])
                add([-e,large]+choices)

    waste = []
    for side,lines,marks in ((0,A,P),(1,AT,Q)):
        for i in H:
            shores = [R[i,j] if not side else L[j,i] for j in H]
            for y in V:
                take = [s[y] for s in shores]
                amo(take)
                z = var()
                waste.append(z)
                add([lines[i][y],z]+take)
                add([-z,-lines[i][y]])
                for a in take:
                    add([-z,-a])
            if i not in marks:
                add([s[0] for s in shores])
            else:
                for s in shores:
                    add([-s[0]])
    card(waste,waste_limit)

    ranks = {(i,j):var() for i,j in combinations(range(12),2)}
    for x,y,z in combinations(range(12),3):
        add([-ranks[x,y],-ranks[y,z],ranks[x,z]])
        add([ranks[x,y],ranks[y,z],-ranks[x,z]])
    for i in H:
        for j in H:
            z = ranks[i-7,j-1]
            add([-R[i,j][0],z])
            add([-L[i,j][0],-z])
    for i,k in combinations(H,2):
        for j,l in combinations(H,2):
            add([-A[i][j],-A[k][j],-A[i][l],-A[k][l]])
    for i in P:
        for j in Q:
            add([-A[i][j]])
    for i,k in combinations(P,2):
        for j in H:
            add([-A[i][j],-A[k][j]])
    for j,k in combinations(Q,2):
        for i in H:
            add([-A[i][j],-A[i][k]])

    # Choose the diagonal only after imposing all independent-label
    # symmetries; the witness rectangles work for any eligible diagonal.
    D = {}
    for rs,cs in ((T,H),(H,T)):
        for i in rs:
            for j in cs:
                z = D[i,j] = var()
                add([-z,A[i][j]])
        for i in rs:
            ls = [D[i,j] for j in cs]
            add(ls)
            amo(ls)
        for j in cs:
            amo([D[i,j] for i in rs])

    F = (1<<n)-1
    models = cuts = 0
    with Minisat22(bootstrap_with=cnf) as s:
        timer = Timer(seconds,s.interrupt)
        timer.start()
        deadline = monotonic()+seconds
        try:
            while monotonic()<deadline:
                ans = s.solve_limited(expect_interrupt=True)
                if ans is not True:
                    return ("UNSAT" if ans is False else "budget",
                            models,cuts,s.accum_stats()["conflicts"])
                models += 1
                sol = set(s.get_model())
                mat = [sum(1<<j for j in V if A[i][j] in sol) for i in V]
                N = [0]*(F+1)
                failed = False
                for X in range(1,F+1):
                    lo = X&-X
                    Z = N[X] = N[X^lo]|mat[lo.bit_length()-1]
                    if Z.bit_count()<min(n,X.bit_count()+3):
                        s.add_clause([A[i][j] for i in bits(X) for j in bits(F^Z)])
                        cuts += 1
                        failed = True
                if not failed:
                    mp = {0:0,**{i:j for (i,j),z in D.items() if z in sol}}
                    a = [sum(1<<j for j in V if j!=i and mat[i]&(1<<mp[j]))
                         for i in V]
                    certify(a)
                    return "HIT",models,cuts,s.accum_stats()["conflicts"]
        finally:
            timer.cancel()
            timer.join()
        return "budget",models,cuts,s.accum_stats()["conflicts"]

jobs = []
for t in range(4):
    for u in range(t+1):
        for shape in SHAPES:
            if t==u and shape=="fork-in":
                continue  # transpose of fork-out
            if t+u>4:
                continue  # 9h>96
            if u==0 and shape!="matching":
                continue  # the two-cover would kill all entrances to Y
            jobs.append((shape,t,u))
jobs.sort(key=lambda p:(p[1]+p[2],p))
print("b=12, excess 6, q=3; SAT scopes after counting, cover, transpose:",
      len(jobs),flush=True)
start = monotonic()
pending = []
for k,p in enumerate(jobs):
    remaining = 248-(monotonic()-start)
    if remaining<1:
        pending.extend(jobs[k:])
        break
    result = branch(*p,max(.5,min(65,remaining/(len(jobs)-k))))
    print("shape,tight root ports",p,"status/models/cuts/conflicts",result,flush=True)
    if result[0]=="HIT":
        break
    if result[0]!="UNSAT":
        pending.append(p)
print("Unresolved q=3 SAT scopes:",pending,flush=True)
```
