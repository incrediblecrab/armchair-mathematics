```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# A cut in the blue layered graph gives a red rectangle at every interface.
# cap(X) is the largest prefix of a right-hand k-clique that can be joined
# entirely in red to X in a left-hand u-clique, without a red P_{k+1}.
# Packing the forbidden right set into a prefix is the most permissive order.
@lru_cache(None)
def caps(k,u):
    out = []
    for x in range(1<<u):
        c = k-x.bit_count()
        for q in range(1,(k+1)//2+1):
            p = k+1-q
            prefix = max(0,u-(p-q))
            if (x & ((1<<prefix)-1)).bit_count() >= q:
                c = min(c,q-1)
        out.append(c)
    return tuple(out)

def check_caps():
    for k in range(3,7):
        a = k+1
        o = [h//2 if h%2 == 0 else k-h//2 for h in range(a)]
        for u in range(1,k+1):
            # Directly enumerate every forbidden occurrence, recording its
            # left support and the smallest prefix containing its right support.
            hits = set()
            for v in combinations(range(u+k),a):
                for path in (o,[k-h for h in o]):
                    edges = [sorted((v[i],v[j])) for i,j in zip(path,path[1:])]
                    cross = [(i,j-u) for i,j in edges if i<u<=j]
                    hits.add((sum(1<<i for i in {i for i,j in cross}),
                              1+max(j for i,j in cross)))
            for x,c in enumerate(caps(k,u)):
                oracle = min([k+1]+[t for y,t in hits if y & x == y])-1
                assert oracle == c,(k,u,x,c,oracle)
    print("single-interface capacities verified by subset and reflection enumeration",flush=True)

class CNF:
    def __init__(self):
        self.n = 0
        self.clauses = []
    def var(self):
        self.n += 1
        return self.n
    def grid(self,n,m):
        return [[self.var() for j in range(m)] for i in range(n)]
    def add(self,*lits):
        self.clauses.append(list(lits))

def no_red(f,k,ws,A,B,C):
    # Positive entries are blue variables, None is fixed red, 0 fixed blue.
    pairs = {(0,1):A,(2,3):B,(0,3):C}
    vs = [(g,h) for g,w in enumerate(ws) for h in range(w)]
    n = len(vs)
    # D,F are literals asserting that paths on t vertices exist at given
    # extremes. All lower implications suffice. Use Python booleans only
    # for fixed predicates, and signed nonzero ints for variables.
    E = [[False]*n for _ in vs]
    for i,(g,h) in enumerate(vs):
        for j in range(i+1,n):
            v,l = vs[j]
            E[i][j] = True if g == v else -pairs[g,v][h][l] if (g,v) in pairs else False
    D = F = E
    def ext(edge,candidates,final):
        if edge is False:
            return False
        candidates = set(q for q in candidates if q is not False)
        if not candidates:
            return False
        if edge is True:
            # Only within one red clique, where every span >=t works.
            assert True in candidates
            return True
        if True in candidates or edge in candidates:
            if final:
                f.add(-edge)
            return edge
        out = None if final else f.var()
        tail = [] if final else [out]
        for q in candidates:
            f.add(-edge,-q,*tail)
        return False if final else out
    for t in range(3,k+2):
        L = [[False]*n for _ in vs]
        R = [[False]*n for _ in vs]
        for i in range(n):
            for j in range(i+t-1,n):
                if E[i][j] is not False:
                    L[i][j] = ext(E[i][j],(F[h][j] for h in range(i+1,j)),t==k+1)
                    R[i][j] = ext(E[i][j],(D[i][h] for h in range(i+1,j)),t==k+1)
        D,F = L,R

def capacity_vars(f,k,bits,m):
    cp = caps(k,len(bits))
    ge = [None]+[f.var() for _ in range(m)]
    for t in range(1,m+1):
        if t>1:
            f.add(-ge[t],ge[t-1])
        for x,c in enumerate(cp):
            if c>=t:
                continue
            inds = [i for i in range(len(bits)) if x>>i&1]
            if all(cp[x^(1<<i)]>=t for i in inds):
                f.add(-ge[t],*[-bits[i] for i in inds])
    return ge

def build(k,w,holes,with_product):
    s,u,v,z = w
    f = CNF()
    A,B,C = f.grid(s,u),f.grid(v,z),f.grid(s,z)
    no_red(f,k,w,A,B,C)
    m = k-holes
    left = [capacity_vars(f,k,row,m) for row in A]
    right = [capacity_vars(f,k,[B[j][l] for j in reversed(range(v))],m)
             for l in range(z)]
    # For any blue C[i,l], start with X=N_A(i), propagate reachable sets to
    # the strict middle, and end with Z=N_B(l). At strict block 1 there are
    # at most cap(X) unreached vertices: shifting these left only weakens the
    # red-rectangle obstruction. At the final strict block at most cap(rev Z)
    # are reached. At each intervening step at most k-width(next) tracks are
    # lost (otherwise reachable x unreached contains a red K_{k+1}).
    # Thus cap(X)+cap(rev Z) >= k-total_strict_middle_deficit.
    for i in range(s):
        for l in range(z):
            for t in range(1,m+1):
                f.add(-C[i][l],left[i][t],right[l][m+1-t])
    if with_product:
        G = f.grid(u,v)
        for h in range(u):
            for j in range(v):
                if u==k and h:
                    f.add(-G[h][j],G[0][j])
                if v==k and j!=v-1:
                    f.add(-G[h][j],G[h][-1])
        for i in range(s):
            for j in range(v):
                reach = f.var()
                for h in range(u):
                    f.add(-A[i][h],-G[h][j],reach)
                for l in range(z):
                    f.add(-reach,-B[j][l],-C[i][l])
        # Every empty rectangle in the middle product itself is subject to
        # the same capacity bound (start from X, exclude Z). Add only
        # inclusion-minimal obstructions. These also imply the Hall bounds.
        cL = caps(k,u)
        cR = [caps(k,v)[int(f'{y:0{v}b}'[::-1],2)] for y in range(1<<v)]
        for x,c in enumerate(cL):
            if c>=m:
                continue
            xs = [h for h in range(u) if x>>h&1]
            for y,d in enumerate(cR):
                if c+d>=m or any(cL[x^(1<<h)]+d<m for h in xs):
                    continue
                ys = [j for j in range(v) if y>>j&1]
                if all(c+cR[y^(1<<j)]>=m for j in ys):
                    f.add(*(G[h][j] for h in xs for j in ys))
    return f

check_caps()
started = monotonic()
for k in (7,8,9):
    stats = Counter()
    D = (k+1)//2
    for ds in range(1,D):
        for dz in range(1,D-ds+1):
            for du in range(D-ds-dz+1):
                for dv in range(D-ds-dz-du+1):
                    if (ds,du)>(dz,dv):
                        continue
                    holes = D-ds-dz-du-dv
                    w = (k-ds,k-du,k-dv,k-dz)
                    results = []
                    for strong in (False,True):
                        if monotonic()-started>248:
                            print("time cutoff before",k,w,strong,"partial",dict(stats),flush=True)
                            raise SystemExit
                        f = build(k,w,holes,strong)
                        with Solver(name='cadical195',bootstrap_with=f.clauses) as sol:
                            sol.conf_budget(18000 if strong else 7000)
                            res = sol.solve_limited()
                            status = 'UNSAT' if res is False else 'RELAXED SAT' if res else 'UNKNOWN'
                            results.append((status,sol.accum_stats()['conflicts']))
                        if res is False:
                            break
                    stats[status] += 1
                    print("k",k,"end widths",w,"holes",holes,
                          "capacity / strengthened results",results,flush=True)
    print("ALL-B",k,dict(stats),"cumulative seconds",round(monotonic()-started,2),flush=True)
```
