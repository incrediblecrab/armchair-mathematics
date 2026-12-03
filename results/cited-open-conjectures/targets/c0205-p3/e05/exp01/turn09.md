```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Finish the pending b=12 matching case, then test the b=13 case
# with one doubly slack vertex z. In the latter, d=7, q=1 is forced:
# d+2p+3+q <= b, 2d >= b+p, and deleting r,z leaves an X->Y arc.
# There are seven heavy rows and columns, all of augmented size five.
# Their matched z,z cell is a diagonal, not an arc requiring a blocker.
def bits(z):
    while z:
        a = z & -z
        yield a.bit_length()-1
        z ^= a

def certificate(a):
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
        F = (1<<n)-1
        rev = [sum(1<<i for i in range(n) if rows[i]>>j&1) for j in range(n)]
        deg = [(i.bit_count(),o.bit_count()) for i,o in zip(rev,rows)]
        assert all(min(d)>=3 for d in deg)
        assert [x for x,d in enumerate(deg) if d==(3,3)] == ([0] if rooted else [])
        assert not any(row&((1<<x)|~F) for x,row in enumerate(rows))
        ds = [(S,F^sum(1<<i for i in S))
              for k in range(3) for S in combinations(range(n),k)]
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
            print("HIT; H masks, root 0:",a)
            print("Splice adjacency, indexed from zero:",[list(bits(z)) for z in rows])
            print("Degrees (indegree,outdegree):",deg)
            print("Strong, deletion sets in size-then-lexicographic order:","1"*len(ds))
            print("Deleted arc = failed ordered pair; blockers:",wit,flush=True)

def branch(b,t,u,seconds):
    n = b+1
    V = list(range(n))
    T,H = V[1:7],V[7:]
    z = b if b==13 else None
    ordinary = [i for i in H if i!=z]
    q = 1 if z is not None else 3
    cells = [(i,j) for i in H for j in H if (i,j)!=(z,z)]
    marks = 6-t-u
    h = 2*len(H)-marks
    waste_limit = 2*len(H)*(n-5) - (n-4)*h
    if waste_limit<0:
        return "missing-cell count exclusion",0,0,0
    pool = IDPool()
    var = pool.id
    A = [[var() for _ in V] for _ in V]
    AT = list(map(list,zip(*A)))
    fixed = {(0,0):True, **{(i,j):(i==j and i<=q) for i in T for j in T}}
    if z is not None:
        fixed[z,z] = True
    else:
        for i in H:
            fixed[i,0] = i in H[:3-t]
            fixed[0,i] = i in H[:3-u]
    cnf = [[A[i][j] if val else -A[i][j]] for (i,j),val in fixed.items()]
    add = cnf.append
    def card(ls,k,lower=False,guard=()):
        ls = list(ls)
        if (lower and k<=0) or (not lower and k>=len(ls)):
            return
        fn = CardEnc.atleast if lower else CardEnc.atmost
        for c in fn(lits=ls,bound=k,vpool=pool).clauses:
            add(list(guard)+c)
    def exact(ls,k):
        ls = list(ls)
        card(ls,k)
        card(ls,k,True)
    def amo(ls):
        for x,y in combinations(ls,2):
            add([-x,-y])

    for lines,k in ((A,t),(AT,u)):
        exact((lines[i][0] for i in T),k)
        exact((lines[i][0] for i in H),3-k)
        for i in T+H:
            exact(lines[i],4 if i in T else 5)
        if z is not None:
            add([lines[i][0] for i in T[1:]])
    exact((A[i][j] for i,j in cells),h)

    # Symmetry leaders compare the entire augmented matrix in one common
    # order. For b=13, the ordinary heavy ports are variables, not fixed;
    # all overlap possibilities, including both root arcs at z, are kept.
    def sym(rp=None,cp=None):
        rows,cols = V.copy(),V.copy()
        for perm,pair in ((rows,rp),(cols,cp)):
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
                f = var()
                add(pre+[x,y,f])
                add(pre+[-x,-y,f])
                pre = [-f]
    for side,k in ((0,t),(1,u)):
        groups = [T[q:]]
        groups += ([ordinary] if z is not None else [H[:3-k],H[3-k:]])
        for group in groups:
            for x,y in zip(group,group[1:]):
                sym((x,y),None) if side==0 else sym(None,(x,y))
    for i in range(1,q):
        sym((i,i+1),(i,i+1))

    contains = []
    for lines in (A,AT):
        sub = {}
        for i in H:
            for k in [0]+T:
                v = sub[k,i] = var()
                for j in V:
                    add([-v,-lines[k][j],lines[i][j]])
            amo([sub[k,i] for k in [0]+T])
        contains.append(sub)
    L,R = {},{}
    for i,j in cells:
        e = A[i][j]
        l = L[i,j] = [var() for _ in V]
        r = R[i,j] = [var() for _ in V]
        for v in l+r:
            add([-v,e])
        add([-e,l[i]])
        add([-e,r[j]])
        add([-e,l[0],r[0]])
        add([-l[0],-r[0]])
        card(l+r,n-2,True,[-e])
        card(l+r,n-2)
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
                v = var()
                choices.append(v)
                add([-v,sub[x,k]])
                add([-v,shore[x]])
                add([-v,-lines[x][y]])
            add([-e,large]+choices)

    waste = []
    for side,lines in ((0,A),(1,AT)):
        for i in H:
            shores = ([R[i,j] for j in H if (i,j) in R] if side==0 else
                      [L[j,i] for j in H if (j,i) in L])
            for y in V:
                take = [s[y] for s in shores]
                amo(take)
                v = var()
                waste.append(v)
                add([lines[i][y],v]+take)
                add([-v,-lines[i][y]])
                for f in take:
                    add([-v,-f])
            # h equals the number of unmarked lines. Each edge has one
            # root assignment; each unmarked line must receive exactly one.
            add([lines[i][0]]+[s[0] for s in shores])
            for s in shores:
                add([-lines[i][0],-s[0]])
    card(waste,waste_limit)

    ranks = {(i,j):var() for i,j in combinations(range(2*len(H)),2)}
    for x,y,w in combinations(range(2*len(H)),3):
        add([-ranks[x,y],-ranks[y,w],ranks[x,w]])
        add([ranks[x,y],ranks[y,w],-ranks[x,w]])
    for i,j in cells:
        v = ranks[i-7,len(H)+j-7]
        add([-R[i,j][0],v])
        add([-L[i,j][0],-v])
        add([-A[i][0],-A[0][j],-A[i][j]])
    for i,k in combinations(H,2):
        for j,l in combinations(H,2):
            rect = ((i,j),(i,l),(k,j),(k,l))
            if all(e in L for e in rect):
                add([-A[x][y] for x,y in rect])
        for j in H:
            if (i,j) in L and (k,j) in L:
                add([-A[i][0],-A[k][0],-A[i][j],-A[k][j]])
            if (j,i) in L and (j,k) in L:
                add([-A[0][i],-A[0][k],-A[j][i],-A[j][k]])

    D = {}
    for rs,cs in ((T,ordinary),(ordinary,T)):
        for i in rs:
            for j in cs:
                v = D[i,j] = var()
                add([-v,A[i][j]])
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
                    mp = {0:0,**{i:j for (i,j),v in D.items() if v in sol}}
                    if z is not None:
                        mp[z] = z
                    a = [sum(1<<j for j in V if i!=j and mat[i]&(1<<mp[j]))
                         for i in V]
                    certificate(a)
                    return "HIT",models,cuts,s.accum_stats()["conflicts"]
        finally:
            timer.cancel()
            timer.join()
        return "budget",models,cuts,s.accum_stats()["conflicts"]

jobs = [(12,2,2)]+[(13,t,u) for t in range(1,4) for u in range(1,t+1)]
start = monotonic()
for k,p in enumerate(jobs):
    remaining = 255-(monotonic()-start)
    if remaining<1:
        print("Not reached:",jobs[k:],flush=True)
        break
    seconds = min(105,remaining) if k==0 else max(1,min(85,remaining/sum(
        1 for b,t,u in jobs[k:] if t+u<=4) if any(t+u<=4 for b,t,u in jobs[k:]) else 1))
    result = branch(*p,seconds)
    print("nonroots,tight root ports",p,"status/models/cuts/conflicts",result,flush=True)
    if result[0]=="HIT":
        break
```
