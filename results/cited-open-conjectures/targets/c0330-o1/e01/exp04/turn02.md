```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Search only at m=10 here. Each leaf in a counterexample must have degree
# >=s+1: at degree s its s neighbors would all be universal, by the common
# K_s requirement. Enlarging a leaf class therefore cannot improve excess.
def experiment(s, seconds):
    pool = IDPool()
    clauses = []
    def new():
        return pool.id()
    T = new()
    clauses.append([T])
    F = -T

    def conj(xs):
        a = frozenset(xs) - {T}
        if F in a or any(-i in a for i in a):
            return F
        if not a:
            return T
        if len(a) == 1:
            return next(iter(a))
        return mkand(a)

    @lru_cache(None)
    def mkand(a):
        u = new()
        clauses.extend([[-u, x] for x in a])
        clauses.append([u]+[-x for x in a])
        return u

    def atmost(xs, limit):
        ys = [x for x in xs if x != T and x != F]
        limit -= sum(x == T for x in xs)
        if limit < 0:
            clauses.append([])
        elif limit < len(ys):
            clauses.extend(CardEnc.atmost(ys, bound=limit, vpool=pool,
                                          encoding=EncType.seqcounter).clauses)

    def atmost_if(lit, xs, bound):
        if bound == 0:
            clauses.extend([[-lit,-x] for x in xs])
        elif bound < len(xs):
            clauses.extend([[-lit]+cl for cl in
                CardEnc.atmost(xs, bound=bound, vpool=pool,
                               encoding=EncType.seqcounter).clauses])

    # Tree classes 0=root; 1,2,3=parents; 4,5,6=their private leaf classes.
    tree = [[F]*7 for _ in range(7)]
    optional = []
    for i,j in combinations(range(7),2):
        if i >= 4:
            continue
        mandatory = (i == 0 and j < 4) or (1 <= i <= 3 and j == i+3)
        v = T if mandatory else new()
        tree[i][j] = tree[j][i] = v
        if not mandatory:
            optional.append((i,j,v))

    d = [[new() for x in range(7)] for c in range(s)]  # deleted incidences
    # WLOG strip universal CORE vertices first. Saturation is preserved upon
    # dropping a universal and reducing s by 1 (swap it into the center).
    # If this reaches s<=3, the proved result applies instead.
    for row in d:
        clauses.append(row[:])
    for a,b in zip(d,d[1:]):
        prefix = T
        for x,y in zip(a,b):
            clauses.append([-prefix,x,-y])  # row a >= row b lexicographically
            prefix = conj([prefix, -conj([x,-y]), -conj([-x,y])])

    # Any s-3 universal vertices suffice for the proved s=3 result.
    tree_univ = [conj([tree[x][y] for y in range(7) if y != x]
                      +[-row[x] for row in d]) for x in range(4)]
    atmost(tree_univ, s-4)

    @lru_cache(None)
    def deficit(mask):
        return tuple(-conj([-row[x] for x in range(7) if mask >> x & 1])
                     for row in d)

    @lru_cache(None)
    def small(mask, r):
        # A proposed tree part R of the common clique leaves enough usable
        # cores exactly when its endpoints and R miss <= |R| distinct cores.
        if r >= s:
            return T
        u = new()
        atmost_if(u, deficit(mask), r)
        return u

    Rlist = []
    for z in range(128):
        R = tuple(x for x in range(7) if z >> x & 1)
        if len(R) > min(s,4) or sum(x >= 4 for x in R) > 1:
            continue
        rc = conj([tree[x][y] for x,y in combinations(R,2)])
        if rc != F:
            Rlist.append((z,R,rc))

    for x in range(7):
        # A deleted core incidence cx requires a common clique whose tree
        # vertices are all joined to c. c itself is excluded by d[c][x].
        opts = [[] for _ in range(s)]
        for z,R,rc in Rlist:
            ok = conj([rc]+[tree[x][j] for j in R])
            if ok == F or not R:
                continue
            ok = conj([ok,small(z | (1<<x),len(R))])
            for c,row in enumerate(d):
                opts[c].append(conj([ok]+[-row[j] for j in R]))
        for c in range(s):
            clauses.append([-d[c][x]]+opts[c])
        for y in range(x,7):
            if (x == y and x < 4) or tree[x][y] == T:
                continue
            opts2 = [tree[x][y]]
            for z,R,rc in Rlist:
                ok = conj([rc]+[tree[i][j] for i in (x,y) for j in R])
                if ok != F:
                    opts2.append(conj([ok,small(z | (1<<x) | (1<<y),len(R))]))
            clauses.append(opts2)

    # Count central edges against the budget; each leaf contributes only its
    # excess over degree s+1. This is equivalent to D>B, not a relaxation.
    budget = [-row[x] for row in d for x in range(4)]
    budget += [v for i,j,v in optional if j < 4]
    for x in range(4,7):
        incident = [-row[x] for row in d] + [tree[x][y] for y in range(4)]
        incident = [e for e in incident if e != T]  # exactly one fixed edge
        atmost([-e for e in incident], len(incident)-s)
        for t in (1,2,3):
            ov = new()
            atmost_if(-ov,incident,s+t-1)
            dup = new()
            clauses += [[-dup,ov],[-ov,dup]]
            budget += [ov,dup]
    atmost(budget,4*s-1)
    with Solver(name='cadical195', bootstrap_with=clauses) as sol:
        clock = monotonic()
        timer = Timer(seconds, sol.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = sol.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        desc = None
        if ans:
            model = set(sol.get_model())
            rows = [sum(1<<j for j in range(7) if row[j] in model) for row in d]
            adds = [(i,j) for i,j,v in optional if v in model]
            D = sum((1 if j<4 else 2) for row in d for j in range(7) if row[j] in model)
            B = sum(1 if j<4 else 2 for i,j in adds)
            desc = (rows,adds,D,B)
        print("s",s,"local-feasible",ans,"seconds",round(monotonic()-clock,2),
              "variables",pool.top,"clauses",len(clauses),
              "model (deletion rows, additions, D, B)",desc,flush=True)
        return ans

for s,seconds in [(4,24),(5,47),(6,55),(7,48),(8,36),(9,24),(10,16)]:
    try:
        ans = experiment(s,seconds)
    except NotImplementedError as e:
        print("solver interrupt not supported:",e,flush=True)
        break
    if ans:
        break
```
