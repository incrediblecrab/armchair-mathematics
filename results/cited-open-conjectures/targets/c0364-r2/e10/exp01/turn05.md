```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
import numpy as np
import sympy as sy
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

P = [(i,j) for j in range(9) for i in range(9-j)]
idx = {p:k for k,p in enumerate(P)}
inside = [k for k,(i,j) in enumerate(P) if i*j*(8-i-j)]
dirs = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
edges, R = [], []
for k,(i,j) in enumerate(P):
    star = [idx.get((i+x,j+y)) for x,y in dirs]
    for a in range(3):
        q,u,v = star[a],star[a-1],star[a+1]
        if None not in (q,u,v):
            row = np.zeros(45,dtype=np.int64)
            row[[k,q]],row[[u,v]] = 1,-1
            R.append(row)
            edges.append((k,q))
R = np.array(R)
D = R[:,inside]
ALL = (1<<84)-1
ei = {frozenset(e):k for k,e in enumerate(edges)}
def rot(p,s):
    i,j = p
    for _ in range(s): i,j = 8-i-j,i
    return i,j
stars = []
circs = []
for k in inside:
    i,j = P[k]
    sp = [ei[frozenset((k,idx[i+x,j+y]))] for x,y in dirs]
    assert not np.any(np.array(dirs).T @ R[sp])
    stars.append(sp)
    circs.append((sum(1<<l for l in sp),[sum(1<<sp[i] for i in c) for c in
                   ((0,3),(1,4),(2,5),(0,2,4),(1,3,5))]))
walls = [[tuple(l for l,e in enumerate(edges) if idx[rot((j,0),s)] in e)
          for j in range(1,8)] for s in range(3)]
absent = [[sum(1<<l for j,e in enumerate(w) if not m>>j&1 for l in e)
           for m in range(128)] for w in walls]
def bits(x):
    while x:
        t = x&-x
        yield t.bit_length()-1
        x -= t
def cost(m):
    b = [0]+[j+1 for j in bits(m)]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(b,b[1:]))
C = list(map(cost,range(128)))
rev = [int(f'{m:07b}'[::-1],2) for m in range(128)]
def patterns(d):
    for p in combinations_with_replacement(range(128),3):
        if sum(C[i] for i in p)==21-d and p<=tuple(sorted(rev[i] for i in p)):
            yield p
def orientations(p):
    return [p] if len(set(p))<3 else [p,(p[0],p[2],p[1])]
def close(q):
    u = ALL & ~(absent[0][q[0]]|absent[1][q[1]]|absent[2][q[2]])
    while True:
        old = u
        for st,cs in circs:
            v = u&st
            if not v or v==st: continue
            t = 0
            for c in cs:
                if c&v==c: t |= c
            u &= ~(v^t)
        if old==u: return u

def egcd(a,b):
    if not b: return abs(a), (1 if a>0 else -1), 0
    g,x,y = egcd(b,a%b)
    return g,y,x-(a//b)*y

r2 = [sum(1<<int(i) for i in np.flatnonzero(r)) for r in R]
@lru_cache(maxsize=16384)
def geom(u):
    rows = list(bits(ALL^u))
    E = D[rows].copy()
    B = np.eye(21,dtype=np.int64)
    extended = False
    while E.size and np.any(E):
        rr,cc = np.where(abs(E)==1)
        if len(rr):
            i,j = int(rr[0]),int(cc[0])
            r = E[i]*E[i,j]
            keep = np.arange(E.shape[1])!=j
            B = B[:,keep]-B[:,j,None]*r[None,keep]
            E = E[:,keep]-E[:,j,None]*r[None,keep]
        else:
            extended = True
            i = int(np.where(np.any(E!=0,axis=1))[0][0])
            nz = np.flatnonzero(E[i])
            j = int(nz[0])
            for t in nz[1:]:
                a,b = int(E[i,j]),int(E[i,t])
                g,x,y = egcd(a,b)
                U = np.array([[x,-b//g],[y,a//g]],dtype=np.int64)
                assert x*(a//g)+y*(b//g)==1
                for M in (E,B): M[:,[j,t]] = M[:,[j,t]]@U
            assert np.count_nonzero(E[i])==1
            E = np.delete(E,j,axis=1)
            B = np.delete(B,j,axis=1)
        assert max(abs(E).max(initial=0),abs(B).max(initial=0)) < 10000
    A = D@B
    assert not np.any(A[rows])
    piv = {}
    for i in rows:
        v = r2[i]
        while v:
            k = v.bit_length()
            if k not in piv:
                piv[k] = v
                break
            v ^= piv[k]
    return A,B,42-len(piv)-B.shape[1],extended

@lru_cache(None)
def grid(d,r):
    V = np.array(list(product(range(-r,r+1),repeat=d)),dtype=np.int64)
    return V[np.any(V,axis=1)]
@lru_cache(None)
def universal(N):
    return int(np.count_nonzero(np.min(grid(2,5)@np.array(N).T,axis=1)>=-1))

stats = Counter()
remaining = []
for p in patterns(2):
    stats["block-cost stratum"] += 1
    gs = [(q,close(q)) for q in orientations(p)]
    gs = [(q,u,*geom(u)) for q,u in gs]
    gaps = sum(m.bit_count() for m in p)
    if any(proj<gaps for q,u,A,B,proj,ex in gs):
        stats["gap projection deficient"] += 1
        continue
    choices = [(q,u,A,B) for q,u,A,B,proj,ex in gs if A.shape[1]==2]
    if not choices:
        stats["no two-dimensional upper space"] += 1
        continue
    if any(universal(tuple(sorted(set(tuple(map(int,r)) for r in A if np.any(r)))))>=3
           for q,u,A,B in choices):
        stats["interior unit thresholds suffice"] += 1
    else:
        remaining.append((p,choices))
        stats["need actual slack constraints"] += 1
print("Dimension-two sieve with saturated kernels:",dict(stats),
      "residual patterns:",[p for p,_ in remaining],flush=True)

# The shared solver uses truncated slacks, but never bounds a real slack above:
# its top threshold means "at least K". Every learned move constraint applies
# globally, even when the next pattern has a different displacement basis.
K = 4
def lit(i,h): return 1+int(i)*K+h-1
pool = IDPool(start_from=84*K+1)
sol = Solver(name='g4')
for i in range(84):
    for h in range(2,K+1): sol.add_clause([-lit(i,h),lit(i,h-1)])
def sum_imp(a,b,c,d):
    for x in range(K+1):
        for y in range(K+1):
            t = x+y
            lower = ([-lit(a,x)] if x else [])+([-lit(b,y)] if y else [])
            for k in range(max(1,t+1-K),min(K,t)+1):
                sol.add_clause(lower+[lit(c,k),lit(d,t+1-k)])
for sp in stars:
    for (a,b),(c,d) in (((0,3),(2,5)),((2,5),(4,1)),((4,1),(0,3))):
        x,y,z,w = sp[a],sp[d],sp[c],sp[b]
        assert np.array_equal(R[x]+R[y],R[z]+R[w])
        sum_imp(x,y,z,w)
        sum_imp(z,w,x,y)

@lru_cache(None)
def conjunction(L):
    if len(L)==1: return L[0]
    a = pool.id()
    for l in L: sol.add_clause([-a,l])
    sol.add_clause([a]+[-l for l in L])
    return a

seen_batches = set()
all_moves = {}
def install_moves(A,B,r):
    V = grid(B.shape[1],r)
    Y = -(V@A.T)
    ok = Y.max(axis=1)<=K
    Y,V = Y[ok],V[ok]
    vv = V@B.T
    goods = []
    for z,dem in zip(vv,Y):
        key = tuple(map(int,z))
        if key not in all_moves:
            req = tuple(lit(j,int(dem[j])) for j in np.flatnonzero(dem>0))
            assert req and np.array_equal(-(D@z),dem)
            f = pool.id()
            sol.add_clause([f]+[-l for l in req])
            all_moves[key] = f
        goods.append(all_moves[key])
    batch = tuple(sorted(goods))
    assert len(set(batch))==len(batch)
    if batch not in seen_batches:
        enc = CardEnc.atmost(goods,bound=2,vpool=pool,encoding=EncType.seqcounter)
        for cl in enc.clauses: sol.add_clause(cl)
        seen_batches.add(batch)

def check(q,u,A,B,interior,r):
    install_moves(A,B,r)
    selector = pool.id()
    ass = [selector]+[-lit(i,1) for i in bits(ALL^u)]
    for s,m in enumerate(q):
        for j in bits(m):
            sol.add_clause([-selector]+[lit(i,1) for i in walls[s][j]])
    groups = {}
    for i,row in enumerate(A):
        if np.any(row): groups.setdefault(tuple(map(int,row)),[]).append(i)
    normals = list(groups)
    N = np.array(normals)
    pos = [conjunction(tuple(lit(i,1) for i in groups[v])) for v in normals]
    if interior: ass += pos
    cuts = 0
    while cuts<1500:
        sol.conf_budget(20000)
        ans = sol.solve_limited(assumptions=ass)
        if ans is False: return "excluded",cuts
        if ans is None: return "SAT budget",cuts
        model = {l for l in sol.get_model() if l>0}
        zero = [i for i,f in enumerate(pos) if f not in model]
        if interior or not zero: return "relaxed anchor survives",cuts
        T = N[zero]
        # LP only proposes a dependence. The actual blocking clause requires
        # a separately verified positive EXACT rational relation on its rows.
        lp = linprog(np.zeros(len(T)),A_eq=np.vstack((T.T,np.ones(len(T)))),
                     b_eq=[0]*B.shape[1]+[1],bounds=(0,None),method="highs")
        if not lp.success: return "relaxed anchor survives",cuts
        jj = np.flatnonzero(lp.x>1e-8)
        ns = sy.Matrix(T[jj].tolist()).T.nullspace()
        if len(ns)!=1 or not (all(x>0 for x in ns[0]) or all(x<0 for x in ns[0])):
            return "dependence not certified",cuts
        sol.add_clause([-selector]+[pos[zero[j]] for j in jj])
        cuts += 1
    return "dimension-cut budget",cuts

for p,choices in remaining:
    for q,u,A,B in choices:
        out = check(q,u,A,B,True,5)
        print("Interior SAT",p,"orientation",q,out,flush=True)
        if out[0]=="excluded": break

pilot = Counter()
for p in patterns(4):
    if sum(pilot.values())>=12: break
    gs = [(q,close(q)) for q in orientations(p)]
    gs = [(q,u,*geom(u)) for q,u in gs]
    if any(proj<sum(m.bit_count() for m in p) for q,u,A,B,proj,ex in gs): continue
    choices = [(q,u,A,B) for q,u,A,B,proj,ex in gs if A.shape[1]==4]
    if not choices: continue
    outcomes = []
    for q,u,A,B in choices:
        out = check(q,u,A,B,False,2)
        outcomes.append((q,out))
        if out[0]=="excluded": break
    pilot[outcomes[-1][1][0]] += 1
    print("Dimension-four pilot",p,outcomes,flush=True)
print("Pilot totals:",dict(pilot),"global distinct zero-boundary moves:",len(all_moves),
      "shared batches of four-hive cuts:",len(seen_batches),flush=True)
sol.delete()
```
