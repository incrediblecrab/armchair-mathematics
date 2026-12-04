```python
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "2"
import itertools, math, time, tempfile, hashlib
from pathlib import Path
from functools import lru_cache
import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import connected_components, breadth_first_order
from sympy import prevprime

start = time.monotonic()
def log(*args):
    print(round(time.monotonic()-start, 1), *args, flush=True)

old = Path("/home/runner/work/_temp/w/s16_tree_lift_l84we__g/A.npz")
work = Path(tempfile.mkdtemp(prefix="s16_exact_", dir=".")).resolve()
log("earlier matrix accessible:", old.is_file(), "new work:", work)

def rebuild():
    def code(a):
        a = np.array(a, dtype=np.uint32).reshape(-1, 8)
        for k in (1, 2, 4):
            b = a.reshape(-1, 2, k)
            f = b[:,0,0] > b[:,1,0]
            b[f] = b[f,::-1,:]
        return a @ (8**np.arange(7,-1,-1,dtype=np.uint32))
    I = tuple(range(8))
    codes = np.unique(code(list(itertools.permutations(I))))
    trees = np.array([[(int(c) >> (3*i)) & 7 for i in reversed(I)]
                      for c in codes], dtype=np.uint8)
    m = len(trees)
    @lru_cache(None)
    def act(r):
        return np.searchsorted(codes, code(np.array(r)[trees])).astype(np.int32)
    def parts(n,k):
        if not n:
            yield ()
        for j in range(min(n,k),0,-1):
            for t in parts(n-j,j):
                yield (j,)+t
    def gens(t):
        b = 0
        for j,k in enumerate(t):
            if k >= 2:
                r = list(I)
                r[b:b+k] = [b+(i+1)%k for i in range(k)]
                yield tuple(r),tuple(r)
                l = list(I)
                l[b:b+k] = [b+(-i)%k for i in range(k)]
                r[b:b+k] = [b+(-1-i)%k for i in range(k)]
                yield tuple(l),tuple(r)
            if j and t[j-1] == k:
                r = list(I)
                r[b-k:b+k] = list(range(b,b+k))+list(range(b-k,b))
                yield tuple(r),tuple(r)
            b += k
    def norm(g):
        inv = [0]*16
        for i,x in enumerate(g):
            inv[x] = i
        seen, cycles = set(), []
        for i in I:
            if i in seen:
                continue
            e, l, r = 2*i, [], []
            while e//2 not in seen:
                seen.add(e//2)
                l.append(e//2)
                r.append(g[e]//2)
                e = inv[g[e]^1]^1
            assert e == 2*i
            cycles.append((len(l),l,r))
        cycles.sort(key=lambda z:-z[0])
        L,R,b = [0]*8,[0]*8,0
        for k,l,r in cycles:
            for j in range(k):
                L[l[j]] = R[r[j]] = b+j
            b += k
        return tuple(z[0] for z in cycles),tuple(L),tuple(R)
    types = list(parts(8,8))
    maps, reps, masses = {},{},[]
    n = 0
    for t in types:
        edges = [(act(l)[:,None]*m+act(r)[None,:]).ravel() for l,r in gens(t)]
        c = np.concatenate(edges)
        r = np.tile(np.arange(m*m,dtype=np.int32),len(edges))
        graph = sparse.coo_matrix((np.ones(len(c),np.uint8),(r,c)),
                                  shape=(m*m,m*m)).tocsr()
        cnt, labels = connected_components(graph,directed=False)
        _,ix,sz = np.unique(labels,return_index=True,return_counts=True)
        maps[t] = labels.reshape(m,m)+n
        reps[t] = np.divmod(ix,m)
        n += cnt
        aut = math.prod(2*k for k in t)*math.prod(math.factorial(t.count(k)) for k in set(t))
        assert np.all((sz.astype(np.int64)*2**30)%aut == 0)
        masses.extend(sz.astype(np.int64)*2**30//aut)
    blocks = []
    for t in types:
        x,y = reps[t]
        g = list(range(16))
        b = 0
        for k in t:
            for i in range(k):
                g[2*(b+i)+1] = 2*(b+(i-1)%k)+1
            b += k
        dst = np.empty((len(x),120),np.int32)
        for j,(a,b) in enumerate(itertools.combinations(range(16),2)):
            g[a],g[b] = g[b],g[a]
            u,l,r = norm(g)
            dst[:,j] = maps[u][act(l)[x],act(r)[y]]
            g[a],g[b] = g[b],g[a]
        M = sparse.csr_matrix((np.ones(dst.size,np.int32),dst.ravel(),
                               120*np.arange(len(x)+1,dtype=np.int32)),shape=(len(x),n))
        M.sum_duplicates()
        blocks.append(M)
    A = sparse.vstack(blocks,format="csr")
    mass = np.array(masses)
    W = A.multiply(mass[:,None]).tocsr()
    assert mass.sum() == math.factorial(16) and (W != W.T).nnz == 0
    i = np.searchsorted(codes,code([I])[0])
    root = maps[(1,)*8][i,i]
    bfs = breadth_first_order(A,root,directed=True,return_predecessors=False)
    assert len(bfs) == n and mass[root] == 32768
    return A[bfs][:,bfs].tocsr()

A = sparse.load_npz(old).tocsr() if old.is_file() else rebuild()
A.sort_indices()
N = A.shape[0]
assert (N,A.nnz) == (40384,2715894) and np.all(A.sum(axis=1) == 120)
sparse.save_npz(work/"A.npz",A)
log("matrix ready")

es = [-48,-34,-30,-28,-27,-24,-22,-21,-20,-18,-16,-15,-14,-13,-12,-11,
      -10,-9,-8,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,
      18,20,21,22,23,24,26,27,28,29,30,32,34,35,36,38,39,40,42,43,44,
      48,50,52,54,55,60,62,64,68,75,78,90,120]
dims = [404250,168168,928746,448448,448448,250250,24024]
d = math.factorial(16)//math.gcd(math.factorial(16),*dims)
q = int(prevprime(2**45))
scale = d * pow(math.prod(-e for e in es)%q,-1,q) % q
F = A.astype(np.float64)
order = np.random.default_rng(160334).permutation(N)
roworder = np.random.default_rng(334016).permutation(N)

def rref(M,p):
    U = np.asarray(M,dtype=np.int64)%p
    ri = np.arange(len(U))
    pv = []
    for j in range(U.shape[1]):
        k = len(pv)
        z = np.flatnonzero(U[k:,j])
        if not len(z):
            continue
        i = k+z[0]
        if i != k:
            U[[k,i]] = U[[i,k]]
            ri[[k,i]] = ri[[i,k]]
        U[k,j:] = U[k,j:]*pow(int(U[k,j]),-1,p)%p
        c = U[:,j].copy()
        c[k] = 0
        U[:,j:] = (U[:,j:] - c[:,None]*U[k,j:])%p
        pv.append(j)
    return np.array(pv,dtype=int),ri[:len(pv)],U[:len(pv)]

B = np.empty((N,384),dtype=np.int64)
used = []
for off in range(0,384,32):
    idx = order[off:off+32]
    V = np.zeros((N,len(idx)),dtype=np.float64)
    V[idx,np.arange(len(idx))] = scale if scale <= q//2 else scale-q
    for e in es:
        U = F @ V
        U -= e*V
        U -= np.rint(U/q)*q
        V = U
    b = V.astype(np.int64)
    # This check is exact even if a projector entry wrapped modulo q:
    # each absolute row sum is at most 120*q/2 < 2**63.
    nz = np.all(A @ b == 0,axis=0)
    g = np.gcd.reduce(np.abs(b),axis=0)
    nz &= g != 0
    k = len(used)
    used.extend(idx[nz].tolist())
    B[:,k:len(used)] = b[:,nz]//g[nz]
    log("projected",off+32,"usable",len(used))
    if len(used) >= 334:
        piv,_,_ = rref(B[roworder[:520],:len(used)],1009)
        log("certified independent",len(piv))
        if len(piv) == 334:
            break
else:
    raise RuntimeError("insufficient independent projector columns")
B = np.ascontiguousarray(B[:,piv])
used = np.array(used)[piv]
np.save(work/"basis.npy",B)
np.save(work/"columns.npy",used)
log("Q-basis saved; maximum coefficient",int(np.abs(B).max()))
del F,V,U,b

def saturate(p):
    # Store residues only; each operation represents an exact integer
    # column replacement, retained as a straight-line certificate.
    Q = p**(21 if p == 3 else 15)
    V = (B % Q).astype(np.float64)
    steps = []
    sample = roworder[:550].copy()
    while True:
        J,idx,R = rref(V[sample],p)
        L = np.setdiff1d(np.arange(334),J)
        if not len(L):
            break
        C = R[:,L].copy()
        C[C>p//2] -= p
        assert Q*334*max(1,p//2) < 2**53
        D = V[:,L] - V[:,J] @ C.astype(np.float64)
        bad = np.flatnonzero(np.any(D.astype(np.int64)%p != 0,axis=1))
        if len(bad):
            sample = np.unique(np.r_[sample,bad[:220]])
            continue
        log("p-saturation",p,"level",len(steps),"rank",len(J),"divide",len(L))
        steps.append((J,L,C))
        Q //= p
        assert Q >= p
        V[:,L] = np.remainder(D/p,Q)
        V[:,J] = np.remainder(V[:,J],Q)
        del D
    S = sample[idx]
    X = V[S].astype(np.int64)%p
    jp,_,rx = rref(np.column_stack((X,np.ones(len(X),dtype=np.int64))),p)
    assert len(jp) == 334 and np.array_equal(jp,np.arange(334))
    a = rx[:,-1]
    bad = np.flatnonzero((V @ a.astype(float)).astype(np.int64)%p != 1)
    log("saturated mod",p,"rank",len(J),"levels",len(steps),
        "rows failing interpolated ones",len(bad))
    if len(bad):
        i = bad[0]
        _,_,r = rref(np.column_stack((X.T,V[i].astype(np.int64)%p)),p)
        c = r[:,-1]
        assert np.all((c @ X-V[i].astype(np.int64))%p == 0)
        val = int((1-c.sum())%p)
        assert val
        np.savez(work/f"obstruction{p}.npz",i=i,S=S,c=c)
        log("FUNCTIONAL",p,"row",int(i),"minus interpolation rows/weights",
            list(zip(S[c!=0].tolist(),c[c!=0].tolist())),"value on ones",val)
    else:
        num = a.astype(object)
        den = 1
        for J,L,C in reversed(steps):
            z = num*p
            z[L] = num[L]
            z[J] -= C.astype(object) @ num[L]
            den *= p
            h = math.gcd(den,*map(int,z))
            num,den = z//h,den//h
        bound = int(np.abs(B).max())*sum(abs(int(x)) for x in num)
        w = (B @ num.astype(np.int64) if bound < 2**63
             else np.concatenate([t.astype(object) @ num for t in np.array_split(B,80)]))
        assert np.all(w%den == 0)
        w //= den
        assert max(map(abs,w)) < (2**63-1)//120
        w = w.astype(np.int64)
        assert np.all(w%p == 1) and np.all(A @ w == 0)
        np.save(work/f"lift{p}.npy",w)
        log("LIFT",p,"denominator",den,"range",int(w.min()),int(w.max()),
            "sha256",hashlib.sha256(w.astype("<i8").tobytes()).hexdigest(),
            "nonzero coefficients",sum(num != 0))
for p in (3,5):
    saturate(p)
```
