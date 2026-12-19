```python
from itertools import combinations, product
from time import monotonic
from functools import lru_cache
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def expansion(rows):
    h = (len(rows) + 1) // 2
    def table(a):
        t = [0]
        for x in a:
            t += [y | x for y in t]
        return t
    lo, hi = table(rows[:h]), table(rows[h:])
    mask = (1 << h) - 1
    return lambda x: lo[x & mask] | hi[x >> h]

def verify(n, arcs, export=False):
    full = (1 << n) - 1
    o, i = [0]*n, [0]*n
    for x,y in arcs:
        o[x] |= 1 << y
        i[y] |= 1 << x
    def reach(rows, r, live):
        seen = work = 1 << r
        while work:
            u = work & -work
            work ^= u
            new = rows[u.bit_length()-1] & live & ~seen
            work |= new
            seen |= new
        return seen
    cert, traces = {}, []
    for d in range(3):
        for ss in combinations(range(n),d):
            S = sum(1 << x for x in ss)
            live = full ^ S
            r = (live & -live).bit_length()-1
            f,b = reach(o,r,live),reach(i,r,live)
            assert f == b == live
            traces.append((S,r,f,b))
            if d != 2:
                continue
            for x,y in arcs:
                if (x,y) in cert or S & ((1<<x)|(1<<y)):
                    continue
                o[x] ^= 1 << y
                L = reach(o,x,live)
                o[x] ^= 1 << y
                R = live ^ L
                if R & (1 << y):
                    assert [(u,v) for u,v in arcs if L>>u&1 and R>>v&1] == [(x,y)]
                    cert[x,y] = (L,S,R)
    assert len(cert) == len(arcs)
    deg = [(a.bit_count(),b.bit_count()) for a,b in zip(i,o)]
    if export:
        assert all(min(p)>=3 and sum(p)>=7 for p in deg)
        print("HIT arcs",sorted(arcs),"degrees(in,out)",deg,
              "reach masks (S,root,F,B)",traces,"sole cuts (L,S,R)",cert,flush=True)
    return len(traces),len(cert),deg.count((3,3))

def run(n,w,deadline):
    m = n-2
    full = (1<<n)-1
    fixed = {(i,i+1) for i in range(m-1)} | {(0,m),(0,m+1),(m,m-1),(m+1,m-1)}
    U = {(x,y) for x in range(n) for y in range(n) if x != y and
         (max(x,y)>=m or y==x+1 or 1<=x-y<=w)}
    E = sorted(U-fixed)
    N = len(E)
    rows,cols = [0]*n,[0]*n
    for j,(x,y) in enumerate(E):
        rows[x] |= 1<<j
        cols[y] |= 1<<j
    rowmask,colmask = expansion(rows),expansion(cols)

    # A cut missed by all fixed arcs is R*L* on each surviving path run.
    # Cuts crossed by a fixed arc impose no intact constraint and cannot
    # certify an optional arc. Exactly two deletions suffice, since we can
    # enlarge any smaller separator while retaining a vertex on either side.
    cuts = set()
    partitions = 0
    for s,t in combinations(range(n),2):
        S = (1<<s)|(1<<t)
        live = full ^ S
        runs = []
        l = 0
        for r in [v for v in (s,t) if v<m]+[m]:
            runs.append([((1<<r)-(1<<q)) for q in range(l,r+1)])
            l = r+1
        for u in (m,m+1):
            if live>>u&1:
                runs.append([0,1<<u])
        for masks in product(*runs):
            L = sum(masks)
            R = live ^ L
            if not L or not R:
                continue
            if (L&1 and R>>m) or (L>>m and R>>(m-1)&1):
                continue
            partitions += 1
            cuts.add(rowmask(L) & colmask(R))

    # If all cuts are hit and e is alone in C, it is alone in any
    # inclusion-minimal cut contained in C. Thus dominance is exact.
    ordered = sorted(cuts,key=lambda c:(c.bit_count(),c))
    count = len(ordered)
    columns = [bytearray((count+7)//8) for _ in E]
    for j,c in enumerate(ordered):
        for f in bits(c):
            columns[f][j>>3] |= 1 << (j&7)
    columns = [int.from_bytes(z,"little") for z in columns]
    alive = (1<<count)-1
    minimal = []
    while alive:
        c = ordered[(alive & -alive).bit_length()-1]
        supersets = alive
        for f in bits(c):
            supersets &= columns[f]
        assert supersets
        alive ^= supersets
        minimal.append(c)

    rim = list(range(m))+[m+1]
    links = [(rim[i-1],v) for i,v in enumerate(rim)] + [(m,v) for v in rim]
    wheel = {(u,v) for x,y in links for u,v in [(x,y),(y,x)]}
    assert fixed <= wheel <= U
    wheel_mask = sum(1<<j for j,e in enumerate(E) if e in wheel)
    wheel_sole = 0
    for c in minimal:
        z = c & wheel_mask
        assert z
        if z.bit_count()==1:
            wheel_sole |= z
    assert wheel_sole == wheel_mask
    print("CUTS",n,w,"ordered partitions, distinct crossing sets, undominated sets",
          (partitions,count,len(minimal)),"wheel (intact,critical,joints)",
          verify(n,sorted(wheel)),flush=True)

    pool = IDPool(start_from=N+1)
    solver = Solver(name="cadical153")
    add = solver.add_clause
    def lower(lits,k,guard=()):
        if k<=0:
            return
        if k>len(lits):
            add(list(guard))
        elif len(lits)<=9:
            for c in combinations(lits,len(lits)-k+1):
                add([*guard,*c])
        else:
            for c in CardEnc.atleast(lits,bound=k,vpool=pool).clauses:
                add([*guard,*c])

    tightO,tightI = [],[]
    maxO = [sum(x==v for x,y in U) for v in range(n)]
    maxI = [sum(y==v for x,y in U) for v in range(n)]
    for v in range(n):
        for lines,mx,tight in [(rows,maxO,tightO),(cols,maxI,tightI)]:
            lits = [j+1 for j in bits(lines[v])]
            d0 = mx[v]-len(lits)
            t = pool.id()
            tight.append(t)
            lower(lits,3-d0)
            lower(lits,4-d0,[t])
            lower([-a for a in lits],len(lits)-(3-d0),[-t])
        add([-tightO[v],-tightI[v]])

    # Shared one-way circuits: z(X) asserts that X contains no selected
    # entry; a(X) asserts that X contains at most one. Only the implication
    # from a witness to the condition is needed, since witnesses are existential.
    def split(c):
        low, high = (c & -c).bit_length()-1,c.bit_length()-1
        k = (low ^ high).bit_length()-1
        boundary = ((high>>k)<<k)
        left = c & ((1<<boundary)-1)
        return left,c^left

    @lru_cache(None)
    def zero(c):
        if c.bit_count()==1:
            return -c.bit_length()
        x,y = split(c)
        p = pool.id()
        add([-p,zero(x)])
        add([-p,zero(y)])
        return p

    @lru_cache(None)
    def amo(c):
        assert c.bit_count()>=2
        x,y = split(c)
        p = pool.id()
        add([-p,zero(x),zero(y)])
        for z in (x,y):
            if z.bit_count()>1:
                add([-p,amo(z)])
        return p

    choices = [[] for _ in E]
    unconditional = set()
    useful = 0
    for c in minimal:
        add([f+1 for f in bits(c)])
        eligible = c
        # Maximal graph with all crossings absent. A sole HEAVY crossing
        # cannot repair a semidegree below 3, and must touch every joint
        # of this maximal graph to permit a joint-free subgraph.
        for v in range(n):
            od = maxO[v]-(rows[v]&c).bit_count()
            ind = maxI[v]-(cols[v]&c).bit_count()
            if min(od,ind)<3:
                eligible = 0
                break
            if od==ind==3:
                eligible &= rows[v]|cols[v]
        if eligible:
            useful += 1
            if c.bit_count()==1:
                unconditional.update(bits(c))
            else:
                q = amo(c)
                for f in bits(eligible):
                    choices[f].append(q)
    for f,(x,y) in enumerate(E):
        if f not in unconditional:
            add([-(f+1),tightO[x],tightI[y],*choices[f]])
    print("ENCODED",n,w,"eligible heavy witness sets/incidences",
          useful,len(unconditional)+sum(map(len,choices)),
          "variables/clauses",solver.nof_vars(),solver.nof_clauses(),flush=True)
    status = None
    while monotonic()<deadline and status is None:
        solver.conf_budget(3000)
        status = solver.solve_limited()
    print("RESULT",n,w,("budget" if status is None else "SAT" if status else "UNSAT"),
          solver.accum_stats(),flush=True)
    if status:
        selected = set(solver.get_model())
        verify(n,sorted(fixed | {e for j,e in enumerate(E,1) if j in selected}),True)
    solver.delete()
    zero.cache_clear()
    amo.cache_clear()
    return status

start = monotonic()
small = run(16,4,start+85)
if not small:
    large = run(18,4,start+205)
    if large is None:
        run(18,3,start+265)
```
