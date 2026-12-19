```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Remaining b=12, excess-seven case. The forest bound gives p=0, q=2,
# and h+m=12: every unmarked heavy line must charge its root incidence
# to exactly one witness. There are 5, 6, or 7 heavy rows; transpose
# reduces this to 5 or 6. Do not prescribe which lines have larger degree.

def bits(z):
    while z:
        a = z & -z
        yield a.bit_length()-1
        z ^= a

def matching(rows, cols, mat):
    def dfs(left, avail):
        if not left:
            return {}
        i = min(left,key=lambda x:(mat[x]&avail).bit_count())
        for j in bits(mat[i]&avail):
            w = dfs(left-{i},avail^(1<<j))
            if w is not None:
                w[i] = j
                return w
        return None
    return dfs(set(rows),sum(1<<j for j in cols))

def certificate(a):
    b = len(a)-1
    g = [0]*(2*b)
    for x,row in enumerate(a):
        for y in bits(row):
            if x == 0:
                g[b+y-1] |= 1<<(y-1)
            elif y == 0:
                g[x-1] |= 1<<(b+x-1)
            else:
                g[x-1] |= 1<<(y-1)
                g[b+y-1] |= 1<<(b+x-1)
    for rows,rooted in [(a,True),(g,False)]:
        n = len(rows)
        F = (1<<n)-1
        rev = [sum(1<<i for i in range(n) if rows[i]>>j&1) for j in range(n)]
        deg = [(i.bit_count(),o.bit_count()) for i,o in zip(rev,rows)]
        assert all(min(d)>=3 for d in deg)
        assert [i for i,d in enumerate(deg) if d==(3,3)] == ([0] if rooted else [])
        assert not any(row&((1<<x)|~F) for x,row in enumerate(rows))
        ds = [(S,F^sum(1<<i for i in S)) for k in range(3)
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
            print("HIT; H row masks",a,"root 0")
            print("Splice adjacency, indexed from zero",[list(bits(z)) for z in rows])
            print("(indegree,outdegree)",deg)
            print("Intact, size-then-lexicographic deletion order:","1"*len(ds))
            print("Removed arc = failed ordered pair; blockers",wit,flush=True)

def branch(r,t,u,seconds):
    c = 12-r
    n = 13
    V = list(range(n))
    X,I = V[1:1+c],V[1+c:]  # tight, heavy nonroot rows
    Y,J = V[1:1+r],V[1+r:]  # tight, heavy nonroot columns
    P,Q = set(I[:3-t]),set(J[:3-u])
    m = len(P)+len(Q)
    h = 12-m
    # The 12 heavy lines contain 94 missing incidences in total.
    # Each heavy rectangle consumes 9, with no reuse on a line.
    waste_limit = 94-9*h
    if waste_limit<0:
        return ("count exclusion",0,0,0)

    pool = IDPool()
    var = pool.id
    A = [[var() for j in V] for i in V]
    AT = list(map(list,zip(*A)))
    fixed = {(0,0):True}
    fixed.update({(i,0):i in P for i in I})
    fixed.update({(0,j):j in Q for j in J})
    fixed.update({(i,j):(i==j and i<=2) for i in X for j in Y})
    cnf = [[A[i][j] if v else -A[i][j]] for (i,j),v in fixed.items()]
    add = cnf.append
    def card(lits,k,lower=False,guard=()):
        lits = list(lits)
        if (lower and k<=0) or (not lower and k>=len(lits)):
            return
        fn = CardEnc.atleast if lower else CardEnc.atmost
        for clause in fn(lits=lits,bound=k,vpool=pool).clauses:
            add(list(guard)+clause)
    def exact(lits,k):
        card(lits,k)
        card(lits,k,True)
    def amo(lits):
        for x,y in combinations(lits,2):
            add([-x,-y])
    def lex(a,b):
        pre = []
        for x,y in zip(a,b):
            add(pre+[x,-y])
            z = var()
            add(pre+[x,y,z])
            add(pre+[-x,-y,z])
            pre = [-z]

    sides = ((A,X,I,Y,J,P,t),(AT,Y,J,X,I,Q,u))
    extras = []
    contain = []
    for lines,tight,high,ot,oh,marks,k in sides:
        exact([lines[i][0] for i in tight],k)
        add([lines[i][0] for i in tight[2:]])
        for i in tight:
            exact(lines[i],4)
        delta = 7-len(high)
        flags = {i:[var() for _ in range(delta)] for i in high}
        for i,fl in flags.items():
            for a,b in zip(fl,fl[1:]):
                add([-b,a])
            exact(lines[i]+[-z for z in fl],5+delta)
        exact([z for fl in flags.values() for z in fl],delta)
        extras.append(flags)
        # Sort heavy lines by degree and forest neighborhood before their
        # light incidences; these independent permutations preserve the ports.
        for group in (tight[2:],sorted(marks),sorted(set(high)-marks)):
            for i,j in zip(group,group[1:]):
                order = [0]+oh+ot
                lex(flags.get(i,[])+[lines[i][a] for a in order],
                    flags.get(j,[])+[lines[j][a] for a in order])
        sub = {}
        for i in high:
            for k0 in [0]+tight:
                z = sub[k0,i] = var()
                for j in V:
                    add([-z,-lines[k0][j],lines[i][j]])
                if flags[i]:
                    add([-z,-flags[i][0]])
            # Only used for a five-cell line. Two distinct tight rows in
            # that line would give three rows with just five neighbors.
            amo([sub[k0,i] for k0 in [0]+tight])
        contain.append(sub)
    lex([A[1][0],A[0][1]]+[A[1][j] for j in J]+[A[i][1] for i in I],
        [A[2][0],A[0][2]]+[A[2][j] for j in J]+[A[i][2] for i in I])

    L,R = {},{}
    for i in I:
        for j in J:
            e = A[i][j]
            l = L[i,j] = [var() for _ in V]
            v = R[i,j] = [var() for _ in V]
            for z in l+v:
                add([-z,e])
            add([-e,l[i]])
            add([-e,v[j]])
            add([-e,l[0],v[0]])
            card(l+v,11,True,[-e])
            card(l+v,11)
            for x in V:
                for y in V:
                    if (x,y)==(i,j) or fixed.get((x,y)) is False:
                        continue
                    add([-l[x],-v[y]]+([] if (x,y) in fixed else [-A[x][y]]))
            for lines,shore,k0,y,tight,sub,fl in (
                (A,l,i,j,X,contain[0],extras[0][i]),
                (AT,v,j,i,Y,contain[1],extras[1][j])
            ):
                large = var()
                other = [shore[x] for x in V if x!=k0]
                card(other,2,True,[-large])
                choices = []
                for x in [0]+tight:
                    z = var()
                    choices.append(z)
                    add([-z,sub[x,k0]])
                    add([-z,shore[x]])
                    add([-z,-lines[x][y]])
                add([-e,large]+choices)
                for k1,z in enumerate(fl):
                    card(other,2+k1,True,[-e,-z])

    w = []
    for direction,(lines,tight,high,ot,oh,marks,k) in enumerate(sides):
        for i in high:
            shores = [R[i,j] if not direction else L[j,i] for j in oh]
            for y in V:
                take = [s[y] for s in shores]
                amo(take)
                z = var()
                w.append(z)
                add([lines[i][y],z]+take)
                add([-z,-lines[i][y]])
                for a in take:
                    add([-z,-a])
            if i not in marks:
                add([s[0] for s in shores])
            else:
                for s in shores:
                    add([-s[0]])
    card(w,waste_limit)

    ranks = {(i,j):var() for i,j in combinations(range(12),2)}
    for x,y,z in combinations(range(12),3):
        add([-ranks[x,y],-ranks[y,z],ranks[x,z]])
        add([ranks[x,y],ranks[y,z],-ranks[x,z]])
    for a,i in enumerate(I):
        for b,j in enumerate(J,start=r):
            add([-R[i,j][0],ranks[a,b]])
            add([-L[i,j][0],-ranks[a,b]])
    for i,k in combinations(I,2):
        for j,l in combinations(J,2):
            add([-A[i][j],-A[k][j],-A[i][l],-A[k][l]])

    F = (1<<13)-1
    models = cuts = 0
    with Minisat22(bootstrap_with=cnf) as solver:
        timer = Timer(seconds,solver.interrupt)
        timer.start()
        deadline = monotonic()+seconds
        try:
            while monotonic()<deadline:
                ans = solver.solve_limited(expect_interrupt=True)
                if ans is not True:
                    return ("UNSAT" if ans is False else "budget",
                            models,cuts,solver.accum_stats()["conflicts"])
                models += 1
                sol = set(solver.get_model())
                mat = [sum(1<<j for j in V if A[i][j] in sol) for i in V]
                N = [0]*(F+1)
                fail = False
                for S in range(1,F+1):
                    lo = S&-S
                    Z = N[S] = N[S^lo]|mat[lo.bit_length()-1]
                    if Z.bit_count()<min(13,S.bit_count()+3):
                        solver.add_clause([A[i][j] for i in bits(S) for j in bits(F^Z)])
                        fail = True
                        cuts += 1
                if fail:
                    continue
                mp = {0:0}
                for rows,cols in ((X,J),(I,Y)):
                    perm = matching(rows,cols,mat)
                    if perm is not None:
                        mp.update(perm)
                        continue
                    C = sum(1<<j for j in cols)
                    for k in range(1,len(rows)+1):
                        for U in combinations(rows,k):
                            Z = N[sum(1<<i for i in U)]&C
                            if Z.bit_count()<k:
                                solver.add_clause([A[i][j] for i in U for j in bits(C^Z)])
                                cuts += 1
                                fail = True
                if not fail:
                    a = [sum(1<<j for j in V if i!=j and mat[i]&(1<<mp[j]))
                         for i in V]
                    certificate(a)
                    return "HIT",models,cuts,solver.accum_stats()["conflicts"]
        finally:
            timer.cancel()
            timer.join()
        return "budget",models,cuts,solver.accum_stats()["conflicts"]

profiles = [(r,t,u) for r in (5,6) for t in (1,2,3) for u in (1,2,3)
            if r==5 or t>=u]
fast = [p for p in profiles if p[1]+p[2]>4]
work = sorted(set(profiles)-set(fast),key=lambda p:(p[1]+p[2],p))
for p in fast:
    print("heavy rows,tight root ports",p,branch(*p,0),flush=True)
start = monotonic()
for k,p in enumerate(work):
    seconds = max(1,min(85,(248-(monotonic()-start))/(len(work)-k)))
    result = branch(*p,seconds)
    print("b=12, excess 7, internal tight crossings 2; heavy rows,tight root ports",
          p,"status/models/cuts/conflicts",result,flush=True)
    if result[0]=="HIT":
        break
```
