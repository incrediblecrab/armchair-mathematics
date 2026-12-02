```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import time, tempfile
from itertools import combinations, permutations, product
from math import comb
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
import sympy as S

start = time.monotonic()
cache = tempfile.mkdtemp(prefix="k4free_flag8_")
print("flag table cache:", cache, flush=True)

# Exact isomorphism reduction by equitable refinement and individualization.
# Vertices interchangeable by a single transposition need not both be tried.
def canonical(g):
    def search(P):
        while True:
            M = [sum(1 << x for x in c) for c in P]
            Q = []
            for c in P:
                buckets = {}
                for x in c:
                    v = tuple((g[x] & m).bit_count() for m in M)
                    buckets.setdefault(v, []).append(x)
                Q.extend(buckets[v] for v in sorted(buckets))
            if len(Q) == len(P):
                break
            P = Q
        for i, c in enumerate(P):
            if len(c) < 2:
                continue
            reps = []
            for x in c:
                if not any((g[x] ^ g[z]) & ~((1 << x) | (1 << z)) == 0 for z in reps):
                    reps.append(x)
            if len(reps) > 1:
                return min(search(P[:i]+[[x], [u for u in c if u != x]]+P[i+1:]) for x in reps)
        order = [x for c in P for x in c]
        return tuple(sum(((g[x] >> z) & 1) << j for j,z in enumerate(order)) for x in order)
    return search([list(range(len(g)))])

graphs = [(0,)]
for n in range(1,8):
    nxt = set()
    for g in graphs:
        triangles = [sum(1 << x for x in c) for c in combinations(range(n),3)
                     if all(g[x] >> z & 1 for x,z in combinations(c,2))]
        for m in range(1 << n):
            if any(m & t == t for t in triangles):
                continue
            nxt.add(canonical(tuple(g[i] | (((m >> i) & 1) << n) for i in range(n))+(m,)))
    graphs = sorted(nxt)
    print("order",n+1,"unlabeled K4-free graphs",len(graphs), flush=True)

E8 = list(combinations(range(8),2))
ipos = {e:i for i,e in enumerate(E8)}
def pos(x,z):
    return ipos[min(x,z),max(x,z)]
A = np.array([sum(((g[x] >> z) & 1) << i for i,(x,z) in enumerate(E8)) for g in graphs], np.uint32)
ng = len(A)

# Coefficient of tr((3A(G)/n)^k) in the induced 8-sample expansion:
# 3^k times the fraction of k-cycles present on distinct sample slots.
# Sampling the eight original vertices WITH replacement makes this identity exact.
counts = np.zeros((ng,9),np.int32)
tot = np.ones(9,np.int64)
for k in range(2,9):
    masks = []
    for c in combinations(range(8),k):
        if k == 2:
            masks.append(1 << pos(*c))
            continue
        for tail in permutations(c[1:]):
            if tail[0] > tail[-1]:
                continue
            w = (c[0],)+tail
            masks.append(sum(1 << pos(w[j-1],w[j]) for j in range(k)))
    M = np.array(masks,np.uint32)
    tot[k] = len(M)
    for j in range(0,ng,150):
        counts[j:j+150,k] = ((A[j:j+150,None] & M) == M).sum(axis=1)
mom = counts*(3**np.arange(9)/tot)
def B(j): return mom[:,2+j]+2*mom[:,3+j]+mom[:,4+j]
R = np.column_stack([4-B(0)/9]+[2*B(j)-B(j+1) for j in range(4)])

# Complete order-five flags on the two distinguished, ORDERED root vertices.
E5 = list(combinations(range(5),2))
p5 = {e:i for i,e in enumerate(E5)}
def relab(m,order):
    return sum(((m >> p5[tuple(sorted((order[x],order[z])))]) & 1) << i for i,(x,z) in enumerate(E5))
k4m = [sum(1 << p5[e] for e in combinations(c,2)) for c in combinations(range(5),4)]
canon5 = np.array([min(relab(m,(0,1)+p) for p in permutations((2,3,4)))
                   if not any(m & t == t for t in k4m) else -1 for m in range(1024)])
flags = sorted(set(canon5)-{-1},key=lambda m:(m & 1,m))
fi = {m:j for j,m in enumerate(flags)}
lookup = np.array([fi.get(v,-1) for v in canon5])
nf = len(flags)
split = sum(not(m & 1) for m in flags)
def induced5(order):
    z = np.zeros(ng,np.uint16)
    for i,(x,v) in enumerate(E5):
        z |= (((A >> pos(order[x],order[v])) & 1) << i).astype(np.uint16)
    return lookup[z]

# P_H[i,j] is the number of ordered root / complementary triple choices
# giving flags i,j in H; 1120 equiprobable choices for each H.
parts = []
for x in range(8):
    for z in range(8):
        if x == z: continue
        rest = set(range(8))-{x,z}
        triples = list(combinations(sorted(rest),3))
        V = {t:induced5((x,z)+t) for t in triples}
        parts.extend((V[t]*nf+V[tuple(sorted(rest-set(t)))]).astype(np.int32) for t in triples)
code = np.array(parts).T.copy()
den = code.shape[1]
assert den == 1120 and code.min() >= 0
P = sparse.csr_matrix((np.ones(code.size,np.int32),code.ravel(),
                       np.arange(ng+1,dtype=np.int32)*den),shape=(ng,nf*nf))
P.sum_duplicates()
del code,parts
v = np.zeros(nf,np.int32)
for b in (0,1):
    for ext in product(range(3),repeat=3):
        c = (0,b)+ext
        idx = sum(int(c[x]!=c[z]) << i for i,(x,z) in enumerate(E5))
        v[lookup[idx]] += 1
assert v[:split].sum() == v[split:].sum() == 27
print("root flag block sizes", split,nf-split,"sparse product entries",P.nnz, flush=True)

# Sufficient rational interval-SOS conditions via local Bernstein coefficients.
y,t = S.symbols("y t")
H = [(1+y)**2/9]+[(1+y)**2*(y-2)*y**j for j in range(4)]
T = []
for minus,lo,hi in [(True,S.Rational(-3,2),0),(False,0,2)]:
    G = [S.cancel(h/(1+y)**2 if minus else (h-int(i==0))/(2-y)) for i,h in enumerate(H)]
    d = max(int(S.degree(g,y)) for g in G)
    for j in range(8):
        l = lo+S.Rational(j,8)*(hi-lo)
        r = lo+S.Rational(j+1,8)*(hi-lo)
        cols = []
        for g in G:
            pp = S.Poly(g.subs(y,l+(r-l)*t),t)
            cols.append([sum(pp.nth(h)*S.Rational(comb(i,h),comb(d,h)) for h in range(i+1))
                         for i in range(d+1)])
        T.extend(zip(*cols))
T = np.array(T,dtype=float)
T /= np.maximum(np.abs(T).max(axis=1),1)[:,None]

sparse.save_npz(os.path.join(cache,"P.npz"),P)
np.savez(os.path.join(cache,"tables.npz"),A=A,counts=counts,tot=tot,R=R,T=T,v=v,
         flags=flags,split=split,den=den)
print("tables ready in",round(time.monotonic()-start,2),"seconds",flush=True)

# Joint LP/PSD column generation. Minimize additive trace relaxation delta.
# Each added column is a flag square; project off the balanced Turan flag
# distribution in both blocks, so every generated square vanishes at equality.
cols = np.empty((ng,0))
for it in range(90):
    if time.monotonic()-start > 240: break
    nc = cols.shape[1]
    result = linprog([0]*4+[1]+[0]*nc,
        A_ub=np.vstack((np.c_[-R[:,1:],-np.ones(ng),cols],
                        np.c_[-T[:,1:],np.zeros((len(T),nc+1))])),
        b_ub=np.r_[R[:,0],T[:,0]],bounds=[(None,None)]*5+[(0,None)]*nc,
        method="highs")
    assert result.success, result.message
    mu = -result.ineqlin.marginals[:ng]
    D = np.asarray(P.T@mu).reshape(nf,nf)/den
    more = []
    mineigs = []
    for sl in (slice(0,split),slice(split,nf)):
        w = v[sl].astype(float)
        proj = np.eye(len(w))-np.outer(w,w)/(w@w)
        block = proj@D[sl,sl]@proj
        vals,Z = np.linalg.eigh((block+block.T)/2)
        mineigs.append(vals[0])
        for j in range(min(7,len(vals))):
            if vals[j] >= -2e-8: break
            f = np.zeros(nf)
            f[sl] = proj@Z[:,j]
            col = (P@np.outer(f,f).ravel())/den
            more.append(col/max(abs(col)))
    if it < 5 or it%5 == 0 or not more:
        print("iteration",it,"columns",nc,"delta",round(result.fun,9),
              "min moment eigenvalues",np.round(mineigs,7),
              "dual graphs",sum(mu>1e-8),"elapsed",round(time.monotonic()-start,1),flush=True)
    if not more or result.fun < 1e-9: break
    cols = np.column_stack([cols]+more)
print("last relaxation delta",result.fun,"polynomial parameters",result.x[:4],flush=True)
```
