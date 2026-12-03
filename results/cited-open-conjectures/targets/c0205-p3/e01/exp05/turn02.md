```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Minisat22
from pysat.card import ITotalizer

# Search the same matched-seam hypothesis without restricting the chamber
# interior to one generator. Relabeling leaves just |entries intersect exits|.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def cuts(n,I,O):
    full = (1 << n)-1
    for s in range(3):
        for T in combinations(range(n),s):
            live = full ^ mask(T)
            L = (live-1) & live
            while L:
                R = live ^ L
                # One of the two fan cuts. Keeping just saturated cuts is
                # enough: with a deficient fan, enlarge its outside blockers.
                if (s+(L&O).bit_count() == 2 or
                    s+(R&I).bit_count() == 2):
                    yield L,R
                L = (L-1) & live

def check(n,I,O,A):
    def trans(A):
        B = [0]*len(A)
        for u,r in enumerate(A):
            for v in bits(r):
                B[v] |= 1<<u
        return B
    B = trans(A)
    deg = [(B[u].bit_count()+((I>>u)&1),A[u].bit_count()+((O>>u)&1))
           for u in range(n)]
    assert all(min(d)>=3 and d!=(3,3) for d in deg)
    edges = {(u,v) for u,row in enumerate(A) for v in bits(row)}
    crit = set()
    for L,R in cuts(n,I,O):
        crossing = [(u,v) for u in bits(L) for v in bits(A[u]&R)]
        assert crossing
        if len(crossing)==1:
            crit.add(crossing[0])
    red = sorted(edges-crit)
    assert all(deg[u][1]>3 and deg[v][0]>3 for u,v in red)
    return red,deg

def direct(n,I,O,A,copies):
    N = n*copies
    D = [row<<(c*n) for c in range(copies) for row in A]
    for c in range(copies):
        for u,v in zip(bits(O),bits(I)):
            D[c*n+u] |= 1<<(((c+1)%copies)*n+v)
    B = [0]*N
    for u,row in enumerate(D):
        for v in bits(row):
            B[v] |= 1<<u
    def reach(M,x,live):
        seen = todo = 1<<x
        while todo:
            b = todo & -todo
            add = M[b.bit_length()-1] & live & ~seen
            todo = (todo^b)|add
            seen |= add
        return seen
    tests = [(T,((1<<N)-1)^mask(T)) for t in range(3)
             for T in combinations(range(N),t)]
    for T,live in tests:
        r = (live&-live).bit_length()-1
        assert reach(D,r,live)==live==reach(B,r,live)
    red,sep = [],[]
    for u in range(n):
        for v in bits(D[u]):
            D[u] ^= 1<<v
            for T,live in tests:
                if u not in T and v not in T and not (reach(D,u,live)&(1<<v)):
                    sep.append((u,v,T))
                    break
            else:
                red.append((u,v))
            D[u] ^= 1<<v
    return len(tests),red,sep

def instance(n,t):
    I = 7
    O = (1<<t)-1 | (((1<<(3-t))-1)<<3)
    E = [(u,v) for u in range(n) for v in range(n) if u!=v]
    index = {e:i+1 for i,e in enumerate(E)}
    top = len(E)
    cnf = []
    def new():
        nonlocal top
        top += 1
        return top
    def at_least_if(lit,X,k):
        cnf.extend([[-lit,*J] for J in combinations(X,len(X)-k+1)])
    for u in range(n):
        orient = new()
        at_least_if(orient,[index[u,v] for v in range(n) if v!=u],
                    4-((O>>u)&1))
        at_least_if(-orient,[index[v,u] for v in range(n) if v!=u],
                    4-((I>>u)&1))
    # Row-major lex leader for simultaneous vertex transpositions that
    # preserve the ports, plus reversal exchanging entry and exit sets.
    def lex(image):
        pref = []
        pairs = [(index[e],index[f]) for e,f in zip(E,image) if e!=f]
        for j,(x,y) in enumerate(pairs):
            cnf.append(pref+[-x,y])
            if j+1<len(pairs):
                q = new()
                cnf.append(pref+[x,y,q])
                cnf.append(pref+[-x,-y,q])
                pref = [-q]
    for u,v in combinations(range(n),2):
        if ((((I>>u)^(I>>v))|((O>>u)^(O>>v)))&1)==0:
            p = list(range(n))
            p[u],p[v]=v,u
            lex([(p[a],p[b]) for a,b in E])
    p = list(range(n))
    for a,b in zip(bits(I&~O),bits(O&~I)):
        p[a],p[b]=b,a
    lex([(p[b],p[a]) for a,b in E])
    # Each fan-cut clause must be hit. An arc is critical iff it is
    # the sole hit in some clause. Share OR gates between rectangles.
    witnesses = [[] for _ in range(len(E)+1)]
    @lru_cache(None)
    def tree(X):
        if len(X)==1:
            return X[0],()
        m = len(X)//2
        a,aa = tree(X[:m])
        b,bb = tree(X[m:])
        g = new()
        cnf.extend([[-a,g],[-b,g],[-g,a,b]])
        return g,((a,b),)+aa+bb
    for L,R in cuts(n,I,O):
        X = tuple(index[u,v] for u in bits(L) for v in bits(R))
        cnf.append(list(X))
        w = new()
        _,splits = tree(X)
        for a,b in splits:
            cnf.append([-w,-a,-b])
        for x in X:
            witnesses[x].append(w)
    allow = []
    for x in range(1,len(E)+1):
        q = new()
        allow.append(q)
        cnf.append([-x,q,*witnesses[x]])
    tree.cache_clear()
    return I,O,E,cnf,allow,top

deadline = monotonic()+239
solutions = []
def search(n,t,seconds,maxred):
    I,O,E,cnf,allow,top = instance(n,t)
    proved = -1
    result = []
    best = None
    with ITotalizer(lits=allow,ubound=maxred,top_id=top) as tot:
        with Minisat22(bootstrap_with=cnf+tot.cnf.clauses) as sol:
            for d in range(maxred+1):
                left = min(seconds,deadline-monotonic())
                if left<0.2:
                    break
                timer = Timer(left,sol.interrupt)
                timer.daemon = True
                timer.start()
                try:
                    ans = sol.solve_limited(assumptions=[-tot.rhs[d]],
                                            expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                    sol.clear_interrupt()
                result.append((d,ans))
                if ans is False:
                    proved=d
                elif ans is True:
                    vals = set(sol.get_model())
                    A = [0]*n
                    for i,(u,v) in enumerate(E,1):
                        if i in vals:
                            A[u] |= 1<<v
                    red,deg = check(n,I,O,A)
                    assert proved<len(red)<=d
                    best=(len(red),n,t,I,O,A,red,deg)
                    solutions.append(best)
                    break
                elif d>0:
                    break
    print("n,port-overlap",n,t,"bounds tested (False=UNSAT,None=timeout)",
          result,"example",None if best is None else (best[5],best[6]),flush=True)
    return best is not None and best[0]==0

found = False
for n,seconds,maxred in [(4,2,4),(5,3,5),(6,4,5),(7,5,4),(8,5,3),(9,4,2)]:
    for t in range(max(0,6-n),4):
        if monotonic()>deadline or search(n,t,seconds,maxred):
            found=True
            break
    if found:
        break
if solutions:
    r,n,t,I,O,A,red,deg = min(solutions)
    print("BEST",n,"I",list(bits(I)),"O",list(bits(O)),"rows",A,
          "degrees(in,out)",deg,"local redundant",red,flush=True)
    for c in (2,3):
        passed,bad,sep = direct(n,I,O,A,c)
        print("DIRECT",c,"intact cuts",passed,"redundant",bad,
              "separators by arc orbit",sep,flush=True)
```
