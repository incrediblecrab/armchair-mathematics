```python
from math import comb
from time import monotonic
from collections import Counter
import numpy as np
from pysat.solvers import Solver

def chain(k, b, x, m, y):
    # Full cliques before the bottleneck use its low ranks; full cliques
    # after it use its high ranks. Both stretches may be empty.
    before, after = max(0, b-4), int(b >= 4)
    w = [len(x)] + [k]*before + [m] + [k]*after + [len(y)]
    assert len(w) == b
    mats = []
    for g, (u,v) in enumerate(zip(w,w[1:])):
        if g == 0:
            X = [[int(j >= x[i]) for j in range(v)] for i in range(u)]
        elif g == b-2:
            X = [[int(i < u-m+y[j]) for j in range(v)] for i in range(u)]
        else:
            X = [[int(j >= i+k-u) for j in range(v)] for i in range(u)]
        mats.append(X)
    return w,mats

def uniform(k):
    m = k//2+1
    s = k-1
    x = [m*(i%2) for i in range(s)]
    y = [m*(1-(s-1-j)%2) for j in range(s)]
    return x,m,y

def certificate(k,w,mats):
    b,n = len(w),sum(w)
    U = np.zeros((n,n),dtype=np.int64)
    ranges = np.cumsum([0]+w)
    reach = np.eye(w[0],dtype=bool)
    for X in mats:
        reach = reach @ np.asarray(X,dtype=bool)
    for g in range(b):
        for h in range(g+1,b):
            X = mats[g] if h==g+1 else ~reach if (g,h)==(0,b-1) else 1
            U[ranges[g]:ranges[g+1],ranges[h]:ranges[h+1]] = X
    R = np.triu(1-U,1).astype(object)
    L,F = R,R
    for _ in range(3,k+2):
        L,F = (R*(F[::-1].cumsum(axis=0)[::-1]-F),
               R*(L.cumsum(axis=1)-L))
    if comb(n,b) >= 2**63:
        U = U.astype(object)
    P = np.linalg.matrix_power(U,b-1)
    return (int(L.sum()),int(F.sum()),int((U*P).sum())),int(P.sum())

start = monotonic()
checked = 0
for k in range(2,27):
    x,m,y = uniform(k)
    for b in (3,4,5,7):
        w,X = chain(k,b,x,m,y)
        assert sum(w) == k*(2*b-1)//2-1
        counts,paths = certificate(k,w,X)
        assert counts == (0,0,0), (k,b,counts)
        assert paths == (k//2)**2*comb(m+b-3,b-2), (k,b,paths)
        checked += 1
        if k in (8,17,26) and b==7:
            print("uniform a,b,n",k+1,b,sum(w),"counts",counts,
                  "increasing blue b-vertex paths",paths,flush=True)
print("uniform N-1 certificates",checked,"seconds",round(monotonic()-start,2),flush=True)

# Now add one vertex at the exact target. Allow *every* coloring of its
# consecutive-interface edges. Old consecutive-interface entries are fixed,
# but ALL first-to-last colors are recomputed, not inherited from the seed.
class Gates:
    def __init__(self):
        self.n = 1
        self.cl = [[1]]
        self.cache = {}
    def var(self):
        self.n += 1
        return self.n
    def gate(self,a,b,is_or):
        unit = 1 if is_or else -1
        if a==unit or b==unit or a==-b:
            return unit
        if a==-unit or a==b:
            return b
        if b==-unit:
            return a
        key = (is_or,min(a,b),max(a,b))
        if key not in self.cache:
            t = self.var()
            self.cache[key] = t
            if is_or:
                self.cl.extend(([-a,t],[-b,t]))
            else:
                self.cl.append([-a,-b,t])
        return self.cache[key]
    def join(self,a,b):
        return self.gate(a,b,True)
    def meet(self,a,b):
        return self.gate(a,b,False)

def extended(k,w,old,gap,pos):
    f = Gates()
    W = w[:]
    W[gap] += 1
    X = []
    def origin(g,i):
        if g != gap or i<pos:
            return i
        return None if i==pos else i-1
    for g,(u,v) in enumerate(zip(W,W[1:])):
        mat = []
        for i in range(u):
            h = origin(g,i)
            row = []
            for j in range(v):
                l = origin(g+1,j)
                row.append(f.var() if h is None or l is None
                           else (1 if old[g][h][l] else -1))
            mat.append(row)
        X.append(mat)
    reach = X[0]
    for mat in X[1:]:
        nxt = []
        for row in reach:
            out = []
            for col in zip(*mat):
                q = -1
                for a,b in zip(row,col):
                    q = f.join(q,f.meet(a,b))
                    if q==1:
                        break
                out.append(q)
            nxt.append(out)
        reach = nxt
    vs = [(g,i) for g,u in enumerate(W) for i in range(u)]
    n = len(vs)
    E = [[-1]*n for _ in vs]
    for i,(g,h) in enumerate(vs):
        for j in range(i+1,n):
            v,l = vs[j]
            if g==v:
                E[i][j] = 1
            elif v==g+1:
                E[i][j] = -X[g][h][l]
            elif g==0 and v==len(W)-1:
                E[i][j] = reach[h][l]
    D,F = E,E
    for t in range(3,k+2):
        dl,fr = [[-1]*n for _ in vs],[[-1]*n for _ in vs]
        cs,rs = [-1]*n,[-1]*n
        for d in range(t-1,n):
            for i in range(n-d):
                j = i+d
                cs[j] = f.join(cs[j],F[i+1][j])
                rs[i] = f.join(rs[i],D[i][j-1])
                dl[i][j] = f.meet(E[i][j],cs[j])
                fr[i][j] = f.meet(E[i][j],rs[i])
                if t==k+1:
                    for val in (dl[i][j],fr[i][j]):
                        if val != -1:
                            f.cl.append([-val])
        D,F = dl,fr
    with Solver(name='cadical195',bootstrap_with=f.cl) as sol:
        sol.conf_budget(30000)
        res = sol.solve_limited()
        if res:
            model = set(sol.get_model())
            mats = [[[int(e in model) for e in row] for row in mat] for mat in X]
            counts,paths = certificate(k,W,mats)
            assert sum(W)==k*(2*len(W)-1)//2 and counts==(0,0,0)
            print("COUNTEREXAMPLE a,b,N",k+1,len(W),sum(W),"widths",W,
                  "blue interface rows in vertex order",
                  [[''.join(map(str,row)) for row in M] for M in mats],
                  "counts",counts,"increasing blue paths",paths,flush=True)
        return 'SAT' if res else 'UNSAT' if res is False else 'UNKNOWN'

extra = {
    8: ([0,5,0,5,5,0,0],5,[5,5,0,0,5,0,5]),
    10: ([0,6,0,6,6,0,6,0,0],6,[6,6,0,0,6,0,6,0,6]),
    11: ([8,0,1,8,4,8,0,1,0],8,[8,7,8,4,0,0,7,0,7]),
    12: ([7,0,0,7,7,0,7,0,7,0,0],7,[7,0,7,0,7,7,0,7,0,0,7]),
    13: ([9,1,11,11,1,6,1,3,1,1],11,[11,10,11,6,6,1,0,9,9,1]),
    14: ([8,0,8,0,0,8,0,8,8,0,0,8,0],8,[8,8,0,0,8,0,8,8,0,0,8,0,8]),
    15: ([10,10,0,1,4,0,10,10,0,10,0,1,0],10,[10,10,0,10,0,10,10,0,4,10,10,0,0]),
    16: ([0,9,0,9,0,9,9,0,0,9,9,0,0,9,0],9,[9,0,9,0,9,0,9,9,0,0,9,9,0,0,9]),
    17: ([9,0,0,9,0,9,0,9,0,9,0,9,0,9,0,0],9,[9,0,9,0,0,9,9,0,9,0,9,0,9,0,9,0]),
}
for k in (11,12,13,14,15,16,17,8,10,18,19,20):
    seeds = [uniform(k)]+([extra[k]] if k in extra else [])
    for idx,(x,m,y) in enumerate(seeds):
        w,old = chain(k,5,x,m,y)
        assert certificate(k,w,old)[0]==(0,0,0)
        stats = Counter()
        for g,u in enumerate(w):
            if u==k:
                continue
            if g in (0,len(w)-1) and u==k-1:
                # A full terminal clique forces its outermost vertex blue
                # to every outside vertex, impossible on an avoiding K_N.
                stats['excluded full end'] += u+1
                continue
            for pos in range(u+1):
                if monotonic()-start>248:
                    print("cutoff",k,idx,g,pos,"partial results",dict(stats),flush=True)
                    raise SystemExit
                status = extended(k,w,old,g,pos)
                stats[status] += 1
                if status=='SAT':
                    raise SystemExit
        print("single-vertex extensions",k,"seed",idx,"widths",w,dict(stats),
              "elapsed",round(monotonic()-start,1),flush=True)
```
