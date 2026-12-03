```python
from collections import Counter
from functools import lru_cache
from itertools import product
from time import monotonic
from pysat.solvers import Solver

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

@lru_cache(None)
def capacities(k,w):
    out = []
    for x in range(1 << w):
        c = k-x.bit_count()
        for q in range(1,(k+1)//2+1):
            p = k+1-q
            prefix = max(0,w-(p-q))
            if (x & ((1<<prefix)-1)).bit_count() >= q:
                c = min(c,q-1)
        out.append(c)
    return tuple(out)

@lru_cache(None)
def obstructions(k,u,v,m):
    # If X has no path to Y across nonempty intervening blocks, then
    # cap(X)+cap(reverse Y) >= k - total deficit of the intervening blocks.
    L = capacities(k,u)
    R = capacities(k,v)
    R = tuple(R[int(f"{x:0{v}b}"[::-1],2)] for x in range(1<<v))
    right = {}
    out = []
    for x in range(1,1<<u):
        low = L[x]
        if low >= m:
            continue
        ix = tuple(indices(x))
        high = min(L[x^(1<<i)] for i in ix)
        if high == low:
            continue
        if (low,high) not in right:
            opts = []
            for y,d in enumerate(R):
                if m-high <= d < m-low:
                    iy = tuple(indices(y))
                    if all(R[y^(1<<j)] >= m-low for j in iy):
                        opts.append(iy)
            right[low,high] = opts
        out.extend((ix,iy) for iy in right[low,high])
    return tuple(out)

class Formula:
    def __init__(self):
        self.n = 0
        self.cl = []
    def var(self):
        self.n += 1
        return self.n
    def grid(self,r,c):
        return [[self.var() for _ in range(c)] for _ in range(r)]
    def cut(self,k,X,m):
        for rows,cols in obstructions(k,len(X),len(X[0]),m):
            self.cl.append([X[i][j] for i in rows for j in cols])
    def compose(self,X,Y,Z):
        for i,row in enumerate(X):
            for h,e in enumerate(row):
                for j,v in enumerate(Y[h]):
                    self.cl.append([-e,-v,Z[i][j]])
    def extremes(self,k,X):
        for i,row in enumerate(X):
            for j,e in enumerate(row):
                if len(X)==k and i:
                    self.cl.append([-e,X[0][j]])
                if len(row)==k and j+1<len(row):
                    self.cl.append([-e,row[-1]])

def forbid_red(f,k,widths,matrices):
    fixed = f.var()
    f.cl.append([fixed])
    vs = [(g,h) for g,w in enumerate(widths) for h in range(w)]
    n = len(vs)
    E = [[0]*n for _ in vs]
    for i,(g,h) in enumerate(vs):
        for j in range(i+1,n):
            v,l = vs[j]
            if g == v:
                E[i][j] = fixed
            elif (g,v) in matrices:
                E[i][j] = -matrices[g,v][h][l]
    D = F = E
    def extend(edge,tails,final):
        ts = set(tails)-{0}
        if not ts:
            return 0
        if fixed in ts or edge in ts:
            if final:
                f.cl.append([-edge])
            return edge
        target = [] if final else [f.var()]
        for t in ts:
            f.cl.append([-edge,-t]+target)
        return 0 if final else target[0]
    for t in range(3,k+2):
        ll = [[0]*n for _ in vs]
        rr = [[0]*n for _ in vs]
        for i in range(n):
            for j in range(i+t-1,n):
                if E[i][j]:
                    ll[i][j] = extend(E[i][j],(F[h][j] for h in range(i+1,j)),t==k+1)
                    rr[i][j] = extend(E[i][j],(D[i][h] for h in range(i+1,j)),t==k+1)
        D,F = ll,rr

def make(k,w,h):
    s,u,v,z = w
    du,dv = k-u,k-v
    f = Formula()
    A,G,B = f.grid(s,u),f.grid(u,v),f.grid(v,z)
    P,Q,C = f.grid(s,v),f.grid(u,z),f.grid(s,z)
    W = [[-e for e in row] for row in C]
    forbid_red(f,k,w,{(0,1):A,(2,3):B,(0,3):C})
    # G = second to penultimate, P = first to penultimate,
    # Q = second to last, W = first to last (red closing entries).
    for X,Y,Z in ((A,G,P),(G,B,Q),(P,B,W),(A,Q,W)):
        f.compose(X,Y,Z)
    for X,m in ((G,k-h),(P,k-h-du),(Q,k-h-dv),(W,k-h-du-dv)):
        f.cut(k,X,m)
        f.extremes(k,X)
    return f

def profiles(k):
    D = (k+1)//2
    for ds in range(1,D):
        for dz in range(1,D-ds+1):
            for du in range(D-ds-dz+1):
                for dv in range(D-ds-dz-du+1):
                    if (ds,du) <= (dz,dv):
                        yield (k-ds,k-du,k-dv,k-dz),D-ds-du-dv-dz

t0 = monotonic()
for k in (9,10,11,12):
    counts = Counter()
    conflicts = 0
    hardest = (0,None)
    for w,h in profiles(k):
        if monotonic()-t0 > 245:
            print("time cutoff",k,dict(counts),"unrun starting at",w,h,flush=True)
            raise SystemExit
        f = make(k,w,h)
        with Solver(name='cadical195',bootstrap_with=f.cl) as sol:
            sol.conf_budget(130000 if k<=10 else 45000)
            res = sol.solve_limited()
            c = sol.accum_stats()['conflicts']
        status = "UNSAT" if res is False else "RELAXED SAT" if res else "UNKNOWN"
        counts[status] += 1
        conflicts += c
        hardest = max(hardest,(c,w),key=lambda x:x[0])
        print(k,w,h,status,c,flush=True)
    print("ALL b>=5, k",k,dict(counts),"conflicts",conflicts,
          "hardest",hardest,"seconds",round(monotonic()-t0,2),flush=True)
```
