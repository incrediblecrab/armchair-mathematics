```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# After stripping universal core vertices, every core row has a deletion.
# A defective interior tree vertex misses at most four cores: a common K_s
# for its missing core edge uses at most three other interiors and one leaf.
# Each leaf misses at most three cores since its degree must be >= s+1.
# Hence the remaining s is at most 4*4 + 3*3 = 25.
def run(s):
    pool = IDPool()
    fresh = pool.id
    T = fresh()
    F = -T
    cnf = [[T]]

    @lru_cache(None)
    def make_and(a):
        u = fresh()
        cnf.extend([[-u,x] for x in a])
        cnf.append([u]+[-x for x in a])
        return u

    def AND(xs):
        a = frozenset(xs)-{T}
        if F in a or any(-x in a for x in a):
            return F
        return T if not a else next(iter(a)) if len(a)==1 else make_and(a)

    def limit(xs, b, guard=T):
        if guard == F:
            return
        b -= xs.count(T)
        ys = [x for x in xs if x not in (T,F)]
        pref = [] if guard==T else [-guard]
        if b < 0:
            cnf.append(pref)
        elif b == 0:
            cnf.extend([pref+[-y] for y in ys])
        elif b < len(ys):
            cc = CardEnc.atmost(ys,bound=b,vpool=pool,encoding=EncType.seqcounter)
            cnf.extend(pref+c for c in cc.clauses)

    t = [[F]*7 for _ in range(7)]
    for i,j in combinations(range(7),2):
        if i >= 4:
            continue
        fixed = (i==0 and j<4) or (1<=i<=3 and j==i+3)
        t[i][j] = t[j][i] = T if fixed else fresh()
    ds = [[fresh() for _ in range(7)] for _ in range(s)]
    for row in ds:
        cnf.append(row[:])
    for a,b in zip(ds,ds[1:]):
        p = T
        for x,y in zip(a,b):
            cnf.append([-p,x,-y])
            p = AND([p,-AND([x,-y]),-AND([-x,y])])
    for x in range(7):
        limit([row[x] for row in ds], 4 if x<4 else 3)
    univ = [AND([t[x][j] for j in range(7) if j!=x]+[-row[x] for row in ds])
            for x in range(4)]
    limit(univ,s-4)

    @lru_cache(None)
    def enough(mask, size):
        if size >= s:
            return T
        u = fresh()
        deficit = [-AND([-row[x] for x in range(7) if mask>>x&1]) for row in ds]
        limit(deficit,size,u)
        return u

    rs = []
    for z in range(128):
        r = [x for x in range(7) if z>>x&1]
        if len(r)>4 or sum(i>=4 for i in r)>1:
            continue
        cl = AND([t[i][j] for i,j in combinations(r,2)])
        if cl != F:
            rs.append((z,r,cl))
    for x in range(7):
        opts = [[] for _ in ds]
        for z,r,cl in rs:
            ok = AND([cl]+[t[x][j] for j in r])
            if not r or ok==F:
                continue
            ok = AND([ok,enough(z | (1<<x),len(r))])
            for o,row in zip(opts,ds):
                o.append(AND([ok]+[-row[j] for j in r]))
        for row,o in zip(ds,opts):
            cnf.append([-row[x]]+o)
        for y in range(x,7):
            if (x==y and x<4) or t[x][y]==T:
                continue
            opt = [t[x][y]]
            for z,r,cl in rs:
                ok = AND([cl]+[t[v][j] for v in (x,y) for j in r])
                if ok!=F:
                    opt.append(AND([ok,enough(z | (1<<x) | (1<<y),len(r))]))
            cnf.append(opt)

    cost = [-row[x] for row in ds for x in range(4)]
    cost += [t[i][j] for i,j in combinations(range(1,4),2)]
    for x in range(4,7):
        inc = [-row[x] for row in ds]+[t[x][y] for y in range(4) if t[x][y]!=T]
        limit([-e for e in inc],len(inc)-s)
        for h in range(1,4):
            u,v = fresh(),fresh()
            limit(inc,s+h-1,-u)
            cnf += [[-u,v],[u,-v]]
            cost += [u,v]
    limit(cost,4*s-1)
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        clock=monotonic()
        timer=Timer(13,sol.interrupt)
        timer.daemon=True
        timer.start()
        try:
            ans=sol.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        desc=None
        if ans:
            model=set(sol.get_model())
            desc=([sum(1<<j for j in range(7) if row[j] in model) for row in ds],
                  [(i,j) for i,j in combinations(range(7),2)
                   if t[i][j] not in (T,F) and t[i][j] in model])
        print("active s",s,"local-feasible",ans,"seconds",round(monotonic()-clock,2),
              "deletion rows and tree additions",desc,flush=True)
        return ans

results={s:run(s) for s in range(11,26)}
print("UNSAT", [s for s,a in results.items() if a is False],
      "unknown", [s for s,a in results.items() if a is None])

# Shrinking all three leaf classes to size two preserves the local clique
# tests (at most one leaf belongs to a clique), including same-class nonedges.
# It cannot increase excess: every extra leaf costs degree-(s+1) >= 0
# relative to the conjectured value throughout 10 <= m <= 19.
for m in range(10,20):
    sizes=[(i,j,m-4-i-j) for i in range(2,m) for j in range(i,m)
           if m-4-i-j>=j]
    print("m",m,"unordered size triples reduced to (2,2,2):",len(sizes))
```
