```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def mask(xs):
    return sum(1 << x for x in xs)

@lru_cache(None)
def colored_trees(t):
    graphs = [nx.empty_graph(1)] if t == 1 else nx.nonisomorphic_trees(t)
    out = []
    for g in graphs:
        color = nx.bipartite.color(g)
        for flip in (0, 1):
            X = sorted(v for v in g if color[v] == flip)
            Y = sorted(v for v in g if color[v] != flip)
            out.append((len(X), tuple(mask(i for i,v in enumerate(X) if g.has_edge(y,v))
                                      for y in Y)))
    return out

def forests(x, y, h):
    n = x+y
    # In the orders tested, n-h is one or two. Include singleton components.
    assert n-h in (1, 2)
    shapes = [(n,)] if n-h == 1 else [(i,n-i) for i in range(1,n//2+1)]
    seen = set()
    for shape in shapes:
        for cs in product(*(colored_trees(t) for t in shape)):
            if sum(c for c,rs in cs) != x:
                continue
            shift, rows = 0, []
            for c, rs in cs:
                rows.extend(r << shift for r in rs)
                shift += c
            rs = tuple(rows)
            assert len(rs) == y and sum(r.bit_count() for r in rs) == h
            if rs not in seen:
                seen.add(rs)
                yield rs

def geometry(k, x, y):
    n = x+y
    full = (1 << n)-1
    X = (1 << x)-1
    rowbits = [0]*(1 << n)
    colbits = [0]*(1 << n)
    col0 = mask(i*n for i in range(n))
    for u in range(1,1 << n):
        b = u & -u
        i = b.bit_length()-1
        rowbits[u] = rowbits[u^b] | (full << (i*n))
        colbits[u] = colbits[u^b] | (col0 << i)
    HH = rowbits[full^X] & colbits[X]
    geom = defaultdict(list)
    for S in combinations(range(n),k-1):
        live = full ^ mask(S)
        P = live
        while P:
            Q = live ^ P
            if P.bit_count() >= 2 and Q.bit_count() >= 2:
                C = rowbits[P] & colbits[Q]
                I, J = P >> x, Q & X
                a,b = (P & X).bit_count(), (Q >> x).bit_count()
                geom[I,J,C & HH].append((a,b,C & ~HH))
            P = (P-1) & live
    return [(I,J,C,I.bit_count(),J.bit_count(),v) for (I,J,C),v in geom.items()]

def subset_min(xs):
    a = [1000]*(1 << len(xs))
    for u in range(1,len(a)):
        b = u & -u
        a[u] = min(a[u^b], xs[b.bit_length()-1])
    return a

def certificate(D,k):
    n=len(D)
    full=(1<<n)-1
    pairs=[(r.bit_count(),sum(q>>i&1 for q in D)) for i,r in enumerate(D)]
    assert (k,k) not in pairs and all(not (r>>i&1) for i,r in enumerate(D))
    cuts=[mask(t) for s in range(k) for t in combinations(range(n),s)]
    def reach(i,S):
        R=1<<i
        while True:
            W=R
            for v in bits(R):
                W |= D[v] & ~S
            if W==R:
                return R
            R=W
    for S in cuts:
        for i in bits(full^S):
            assert reach(i,S)==full^S
    cert=[]
    for i,r in enumerate(D):
        for j in bits(r):
            D[i] ^= 1<<j
            S=next(S for S in cuts if not S&((1<<i)|(1<<j)) and not reach(i,S)&(1<<j))
            cert.append((i,j,S))
            D[i]=r
    print("CERTIFIED k,n,D row masks,(out,in),verified cut count,arc separator masks:",
          k,n,D,pairs,len(cuts),cert,flush=True)

def check(k,x,y,rs,geom):
    # Contract an avoiding matching. X: low-out only, Y: low-in only.
    # All Y->X arcs are fixed to the forest. The other three blocks are free.
    n=x+y
    m=k+1
    h=sum(r.bit_count() for r in rs)
    qmax=h-max(x,y)
    H=sum(r << ((x+i)*n) for i,r in enumerate(rs))
    dy=[r.bit_count() for r in rs]
    dx=[sum(r>>j&1 for r in rs) for j in range(x)]
    sy=[v+y-1-m for v in dy]
    sx=[v+x-1-m for v in dx]
    if min(sy+sx)<0:
        return "degree"
    limY,limX=subset_min(sy),subset_min(sx)
    missingX=x*(x-1-k)+qmax
    missingY=y*(y-1-k)+qmax
    private={1<<e:set() for e in bits(H)}
    expansion=set()
    for I,J,block,ni,nj,opts in geom:
        hit=H & block
        if hit & (hit-1):
            continue
        target=private[hit] if hit else expansion
        for a,b,F in opts:
            # For a witness all free arcs from P to Q must be absent.
            # Y tails and X heads must still attain degree at least m.
            if b<=limY[I] and a<=limX[J] and a*nj<=missingX and ni*b<=missingY:
                target.add(F)
    if not all(private.values()):
        return "no potential separator"

    pool=IDPool(start_from=n*n+1)
    def var(i,j):
        return 1+i*n+j
    cnf=[]
    for i in range(x):
        xs=[var(i,j) for j in range(n) if i!=j]
        cnf.extend(CardEnc.equals(xs,bound=k,vpool=pool).clauses)
        xs=[var(j,i) for j in range(x) if i!=j]
        if dx[i]<m:
            cnf.extend(CardEnc.atleast(xs,bound=m-dx[i],vpool=pool).clauses)
    for i in range(x,n):
        xs=[var(j,i) for j in range(n) if i!=j]
        cnf.extend(CardEnc.equals(xs,bound=k,vpool=pool).clauses)
        xs=[var(i,j) for j in range(x,n) if i!=j]
        if dy[i-x]<m:
            cnf.extend(CardEnc.atleast(xs,bound=m-dy[i-x],vpool=pool).clauses)
    lowlow=[var(i,j) for i in range(x) for j in range(x,n)]
    cnf.extend(CardEnc.atmost(lowlow,bound=qmax,vpool=pool).clauses)
    cnf.extend(CardEnc.atleast(lowlow,bound=k,vpool=pool).clauses)
    for F in expansion:
        cnf.append([e+1 for e in bits(F)])
    for Fs in private.values():
        if 0 in Fs:
            continue
        minimal=[]
        selectors=[]
        for F in sorted(Fs,key=int.bit_count):
            if any(f & F == f for f in minimal):
                continue
            minimal.append(F)
            z=pool.id()
            selectors.append(z)
            cnf.extend([[-z,-e-1] for e in bits(F)])
        cnf.append(selectors)
    with Solver(name="g3",bootstrap_with=cnf) as sol:
        sol.conf_budget(60000)
        ans=sol.solve_limited()
        if ans is None:
            return "unresolved conflict limit"
        if not ans:
            return "UNSAT"
        model=set(sol.get_model())
        D=[mask(j for j in range(n) if j!=i and
                ((i>=x and j<x and rs[i-x]>>j&1) or
                 ((i<x or j>=x) and var(i,j) in model))) for i in range(n)]
        certificate(D,k)
        return "CERTIFIED"

def run(k,n,start):
    # Let x,y be the counts of low rows/columns, p=n-x-y the count of
    # matched high-high pairs, q the low-low edge count, H all high-high
    # edges including p matched edges. With m=k+1, expansion gives q>=k-p.
    # Degree sums give H>=n-min(x,y)+m*p+q, while Mader's forest gives
    # H<=n+2*p-1. Thus min(x,y)>=m+(k-2)*p and n>=2m+(2k-3)*p.
    # At the orders below p=0, so no matched edge is high-high; all matched
    # edges touch a low end and are indispensable even before contraction.
    m=k+1
    assert n < 2*m+2*k-3
    total=Counter()
    for y in range(m,n//2+1):
        x=n-y
        g=geometry(k,x,y)
        for h in range(x+k,n):
            stats=Counter()
            for rs in forests(x,y,h):
                if monotonic()-start>252:
                    print("TIME LIMIT: partial stratum k,n,x,y,h:",k,n,x,y,h,dict(stats),flush=True)
                    return False
                verdict=check(k,x,y,rs,g)
                stats[verdict]+=1
                if verdict=="CERTIFIED":
                    return False
            total.update(stats)
            print("finished k,n,x,y,h,forest encodings:",k,n,x,y,h,dict(stats),flush=True)
    print("COMPLETE k,n,totals:",k,n,dict(total),flush=True)
    return True

start=monotonic()
for k,n in [(3,10),(4,12)]:
    if not run(k,n,start):
        break
```
