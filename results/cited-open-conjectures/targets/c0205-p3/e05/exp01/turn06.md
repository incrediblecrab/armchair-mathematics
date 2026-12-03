```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Next exact scope: b=12, six (3,4) and six (4,3) nonroots, and exactly
# two internal tight-tail -> tight-head arcs. Those arcs must be a matching:
# otherwise deleting their common endpoint and the root separates the banks.
# In the augmented matrix all heavy lines have sum five and tight lines four.
def bits(z):
    while z:
        b = z & -z
        yield b.bit_length()-1
        z ^= b

def verify(a, rooted):
    n = len(a)
    F = (1 << n)-1
    t = [sum(1 << x for x in range(n) if a[x] >> j & 1) for j in range(n)]
    deg = [(i.bit_count(),o.bit_count()) for i,o in zip(t,a)]
    assert all(min(d)>=3 for d in deg)
    assert [i for i,d in enumerate(deg) if d==(3,3)] == ([0] if rooted else [])
    assert all(not a[i] & ((1 << i) | ~F) for i in range(n))
    ds = [(S,F ^ sum(1 << i for i in S))
          for k in range(3) for S in combinations(range(n),k)]
    def reach(rows,x,K):
        seen = front = 1 << x
        while front:
            ns = 0
            for i in bits(front):
                ns |= rows[i]
            front = ns & K & ~seen
            seen |= front
        return seen
    for S,K in ds:
        x = (K & -K).bit_length()-1
        assert reach(a,x,K)==reach(t,x,K)==K
    wit = {}
    for x,row in enumerate(a):
        for y in bits(row):
            if rooted and min(deg[x][1],deg[y][0])==3:
                continue
            g = a.copy()
            g[x] ^= 1 << y
            for S,K in ds:
                if x in S or y in S or (rooted and 0 in S):
                    continue
                if not reach(g,x,K) & (1 << y):
                    wit[x,y] = S
                    break
            else:
                raise AssertionError(("uncertified",rooted,x,y))
    return deg,len(ds),wit

def report_hit(a):
    verify(a,True)
    b = len(a)-1
    g = [0]*(2*b)
    for x,row in enumerate(a):
        for y in bits(row):
            if x==0:
                g[b+y-1] |= 1 << (y-1)
            elif y==0:
                g[x-1] |= 1 << (b+x-1)
            else:
                g[x-1] |= 1 << (y-1)
                g[b+y-1] |= 1 << (b+x-1)
    deg,c,wit = verify(g,False)
    print("HIT; H row masks, root 0:",a)
    print("Splice adjacency, indexed from zero:",[list(bits(z)) for z in g])
    print("Degrees (in,out):",deg)
    print("Intact checks in size-then-lexicographic order:","1"*c)
    print("Removed arc = failed ordered pair; blockers:",wit,flush=True)

def branch(t,u,seconds):
    # t tight predecessors, u tight successors of root; transpose gives t>=u.
    # Row and column indices are independent until the matchings are chosen.
    n = 13
    V = range(n)
    T = list(range(1,7))
    H = list(range(7,13))
    pm = set(H[:3-t])
    qm = set(H[:3-u])
    m = len(pm)+len(qm)
    h = 11-m
    # Across all heavy lines there are 12*(13-5) missing cells, counted
    # by line. Each heavy witness needs 13-2-2 distinct such incidences.
    waste_budget = 96-9*h
    if waste_budget<0:
        return "excluded by missing-cell count",0,0,0
    vpool = IDPool()
    var = vpool.id
    A = [[var() for j in V] for i in V]
    AT = list(map(list,zip(*A)))
    fixed = {(0,0):True}
    fixed.update({(i,0):i in pm for i in H})
    fixed.update({(0,j):j in qm for j in H})
    fixed.update({(i,j):(i==j and i<=2) for i in T for j in T})
    cnf = [[A[i][j] if val else -A[i][j]] for (i,j),val in fixed.items()]
    add = cnf.append
    def card(lits,k,lower=False,guard=()):
        enc = CardEnc.atleast if lower else CardEnc.atmost
        for c in enc(lits=list(lits),bound=k,vpool=vpool).clauses:
            add(list(guard)+c)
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
    for lines,ports in ((A,t),(AT,u)):
        exact([lines[i][0] for i in T],ports)
        add([lines[i][0] for i in T[2:]])
        for i in T+H:
            exact(lines[i],4 if i in T else 5)
    # Choose the same ordering for the two exceptional matching edges on
    # their two sides, and sort twins of the fixed submatrix independently.
    lex([A[1][0],A[0][1]],[A[2][0],A[0][2]])
    for lines,marks in ((A,pm),(AT,qm)):
        for group in (T[2:], sorted(marks), sorted(set(H)-marks)):
            for i,j in zip(group,group[1:]):
                lex(lines[i],lines[j])
    M = {}
    for rows,cols in ((T,H),(H,T)):
        for i in rows:
            for j in cols:
                z = M[i,j] = var()
                add([-z,A[i][j]])
        for i in rows:
            line = [M[i,j] for j in cols]
            add(line)
            amo(line)
        for j in cols:
            amo([M[i,j] for i in rows])

    # A two-row tail shore through i is possible only when the other row
    # is tight and is exactly N(i) minus the exceptional column. Moreover
    # at most one other row is contained in N(i): three rows in five
    # columns would violate 3-expansion. The transpose is identical.
    contain = []
    for lines in (A,AT):
        sub = {}
        for i in H:
            for k in [0]+T:
                z = sub[k,i] = var()
                for j in V:
                    add([-z,-lines[k][j],lines[i][j]])
            amo([sub[k,i] for k in [0]+T])
        contain.append(sub)

    L,R = {},{}
    for i in H:
        for j in H:
            e = A[i][j]
            l = L[i,j] = [var() for x in V]
            r = R[i,j] = [var() for x in V]
            for z in l+r:
                add([-z,e])
            add([-e,l[i]])
            add([-e,r[j]])
            add([-e,l[0],r[0]])
            card(l+r,11,True,[-e])
            for x in V:
                for y in V:
                    if (x,y)==(i,j) or fixed.get((x,y)) is False:
                        continue
                    c = [-l[x],-r[y]]
                    if (x,y) not in fixed:
                        c.append(-A[x][y])
                    add(c)
            for lines,shore,k,y,sub in (
                (A,l,i,j,contain[0]),(AT,r,j,i,contain[1])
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

    skipped,waste = [],[]
    for lines,marks,side in ((A,pm,0),(AT,qm,1)):
        for i in H:
            shores = [R[i,j] if side==0 else L[j,i] for j in H]
            for y in V:
                take = [s[y] for s in shores]
                amo(take)
                w = var()
                waste.append(w)
                add([lines[i][y],w]+take)
            own = [s[0] for s in shores]
            if i in marks:
                for z in own:
                    add([-z])
            else:
                z = var()
                skipped.append(z)
                add([z]+own)
    amo(skipped)                 # 12-m unmarked nodes, 11-m heavy edges
    card(waste,waste_budget)

    # Orient an edge from the endpoint to which its root incidence is
    # charged. The heavy graph of H is a forest, so a topological ordering
    # of this orientation always exists.
    lt = {(i,j):var() for i,j in combinations(range(12),2)}
    def earlier(i,j):
        return lt[i,j] if i<j else -lt[j,i]
    for x,y,z in combinations(range(12),3):
        add([-earlier(x,y),-earlier(y,z),earlier(x,z)])
        add([earlier(x,y),earlier(y,z),-earlier(x,z)])
    for i in H:
        for j in H:
            z = earlier(i-7,j-1)
            add([-R[i,j][0],z])
            add([-L[i,j][0],-z])

    models = cuts = 0
    F = (1<<n)-1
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
                    lo = X & -X
                    Z = N[X] = N[X^lo] | mat[lo.bit_length()-1]
                    if Z.bit_count()<min(n,X.bit_count()+3):
                        s.add_clause([A[i][j] for i in bits(X) for j in bits(F^Z)])
                        cuts += 1
                        failed = True
                if not failed:
                    mp = {0:0,**{i:j for (i,j),z in M.items() if z in sol}}
                    a = [sum(1<<j for j in V if j!=i and mat[i]&(1<<mp[j]))
                         for i in V]
                    report_hit(a)
                    return "HIT",models,cuts,s.accum_stats()["conflicts"]
        finally:
            timer.cancel()
            timer.join()
        return "budget",models,cuts,s.accum_stats()["conflicts"]

profiles = [(3,3),(3,2),(2,2),(3,1),(2,1),(1,1)]
start = monotonic()
for k,(t,u) in enumerate(profiles):
    seconds = max(1,min(85,(248-(monotonic()-start))/(len(profiles)-k)))
    result = branch(t,u,seconds)
    print("b=12, balanced degree excess 6, internal tight crossings 2;",
          "tight root ports", (t,u), "status/models/expansion cuts/conflicts",
          result,flush=True)
    if result[0]=="HIT":
        break
```
