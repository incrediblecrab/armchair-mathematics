```python
import os
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[k] = "2"
import itertools, math, time, hashlib
from functools import lru_cache
import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import connected_components, breadth_first_order
from sympy import prevprime, factorint

tm = time.monotonic()
def log(*args):
    print(round(time.monotonic()-tm, 2), *args, flush=True)

I = tuple(range(8))
def code(a):
    a = np.array(a, dtype=np.uint32).reshape(-1, 8)
    for k in (1, 2, 4):
        b = a.reshape(-1, 2, k)
        f = b[:,0,0] > b[:,1,0]
        b[f] = b[f,::-1,:]
    return a @ (8**np.arange(7,-1,-1,dtype=np.uint32))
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
        e,l,r = 2*i,[],[]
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
maps,reps,masses = {},{},[]
N = 0
for t in types:
    edges = [(act(l)[:,None]*m+act(r)[None,:]).ravel() for l,r in gens(t)]
    c = np.concatenate(edges)
    r = np.tile(np.arange(m*m,dtype=np.int32),len(edges))
    M = sparse.coo_matrix((np.ones(len(c),np.uint8),(r,c)),
                          shape=(m*m,m*m)).tocsr()
    cnt,lab = connected_components(M,directed=False)
    _,ix,sz = np.unique(lab,return_index=True,return_counts=True)
    maps[t] = lab.reshape(m,m)+N
    reps[t] = np.divmod(ix,m)
    N += cnt
    aut = math.prod(2*k for k in t)*math.prod(math.factorial(t.count(k)) for k in set(t))
    assert np.all((sz.astype(np.int64)*2**30)%aut == 0)
    masses.extend(sz.astype(np.int64)*2**30//aut)

blocks, flags, desc = [],[],[]
for t in types:
    x,y = reps[t]
    g = list(range(16))
    b = 0
    for k in t:
        for i in range(k):
            g[2*(b+i)+1] = 2*(b+(i-1)%k)+1
        b += k
    # The indicator of permutations preserving the partition into quartets.
    rq = np.argsort(trees[y],axis=1)//2
    inputs = (2*trees[x][:,:,None] + np.arange(2)).reshape(-1,16)
    qs = np.take_along_axis(rq,np.array(g)[inputs]//2,axis=1).reshape(-1,4,4)
    flags.extend(np.all(qs == qs[:,:,:1],axis=(1,2)))
    desc.extend(zip(itertools.repeat(types.index(t)),x.tolist(),y.tolist()))
    dst = np.empty((len(x),120),np.int32)
    for j,(a,b) in enumerate(itertools.combinations(range(16),2)):
        g[a],g[b] = g[b],g[a]
        u,l,r = norm(g)
        dst[:,j] = maps[u][act(l)[x],act(r)[y]]
        g[a],g[b] = g[b],g[a]
    M = sparse.csr_matrix((np.ones(dst.size,np.int32),dst.ravel(),
                           120*np.arange(len(x)+1,dtype=np.int32)),shape=(len(x),N))
    M.sum_duplicates()
    blocks.append(M)
A = sparse.vstack(blocks,format="csr")
mass = np.array(masses)
W = A.multiply(mass[:,None]).tocsr()
assert mass.sum() == math.factorial(16) and (W != W.T).nnz == 0
i = np.searchsorted(codes,code([I])[0])
bfs = breadth_first_order(A,maps[(1,)*8][i,i],directed=True,return_predecessors=False)
A = A[bfs][:,bfs].tocsr()
A.sort_indices()
mass = mass[bfs]
desc = np.array(desc)[bfs]
flag = np.array(flags)[bfs]
assert (N,A.nnz) == (40384,2715894) and np.all(A.sum(axis=1) == 120)
assert mass[flag].sum() == 24**5
del W, blocks, dst, M

es = [-48,-34,-30,-28,-27,-24,-22,-21,-20,-18,-16,-15,-14,-13,-12,-11,
      -10,-9,-8,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,
      18,20,21,22,23,24,26,27,28,29,30,32,34,35,36,38,39,40,42,43,44,
      48,50,52,54,55,60,62,64,68,75,78,90,120]
dims = [404250,168168,928746,448448,448448,250250,24024]
d = math.factorial(16)//math.gcd(math.factorial(16),*dims)
q = int(prevprime(2**45))
scale = d*pow(math.prod(-e for e in es)%q,-1,q)%q
scale -= q*(scale>q//2)
F = A.astype(float)
def project(V):
    V *= scale
    for e in es:
        U = F @ V
        U -= e*V
        U -= np.rint(U/q)*q
        V = U
    b = V.astype(np.int64)
    assert np.array_equal(b,V) and not np.any(A @ b)
    div = np.gcd.reduce(np.abs(b),axis=0)
    return b//np.maximum(div,1)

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
        U[[k,i]] = U[[i,k]]
        ri[[k,i]] = ri[[i,k]]
        U[k,j:] = U[k,j:]*pow(int(U[k,j]),-1,p)%p
        c = U[:,j].copy()
        c[k] = 0
        U[:,j:] = (U[:,j:]-c[:,None]*U[k,j:])%p
        pv.append(j)
    return np.array(pv,dtype=int),ri[:len(pv)],U[:len(pv)]

order = np.random.default_rng(160334).permutation(N)[:352]
roworder = np.random.default_rng(334016).permutation(N)
B = np.empty((N,len(order)),dtype=np.int64)
for j in range(0,len(order),32):
    V = np.zeros((N,32),dtype=float)
    V[order[j:j+32],np.arange(32)] = 1
    B[:,j:j+32] = project(V)
J,_,_ = rref(B[roworder[:520]],1009)
assert len(J) == 334
B = np.ascontiguousarray(B[:,J])
order = order[J]
log("projector denominator, factors:",d,factorint(d),"rational basis",B.shape)

# Try a short certificate before doing lattice saturation. All sources
# here are columns or sums of columns of the very same projector.
structured = project(np.column_stack((flag,desc[:,0,None] == np.arange(len(types)))).astype(float))
names = ["quartet subgroup"] + [str(t) for t in types]
for p in (3,5):
    w = None
    for j,z in enumerate(structured.T):
        residue = int(z[0]%p)
        if residue and np.all(z%p == residue):
            w = z*pow(residue,-1,p)
            log("single structured source",p,names[j],"scale",pow(residue,-1,p))
            break
    if w is None:
        J,idx,R = rref(B[roworder[:550]],p)
        S = roworder[:550][idx]
        X = B[S]%p
        _,_,R = rref(np.column_stack((X[:,J],np.ones(len(S),dtype=np.int64))),p)
        coeff = np.zeros(334,dtype=np.int64)
        coeff[J] = R[:,-1]
        assert np.all((B%p) @ coeff%p == 1)
        if p == 3 and len(J) <= 23:
            # Search for a representation by at most four signed columns,
            # using an injective ternary encoding on independent rows.
            Y = np.concatenate((X.T,-X.T),axis=0)%3
            a,b = np.triu_indices(len(Y),1)
            mask = a%334 != b%334
            a,b = a[mask],b[mask]
            Y2 = (Y[a]+Y[b])%3
            powers = 3**np.arange(len(S),dtype=np.int64)
            keys = Y2 @ powers
            ix = np.argsort(keys)
            targets = ((1-Y2)%3) @ powers
            loc = np.minimum(np.searchsorted(keys[ix],targets),len(ix)-1)
            hits = np.flatnonzero(keys[ix[loc]] == targets)
            if len(hits):
                h = hits[0]
                v = ix[loc[h]]
                coeff[:] = 0
                for c in (a[h],b[h],a[v],b[v]):
                    coeff[c%334] += 1 if c<334 else -1
        coeff = (coeff+p//2)%p-p//2
        w = B @ coeff
        log("explicit source terms (cycle-type index, left tree, right tree, coefficient)",
            p,[(*map(int,desc[h]),int(c)) for h,c in zip(order,coeff) if c])
    assert np.max(np.abs(w)) < (2**63-1)//120 and not np.any(A @ w) and np.all(w%p == 1)
    log("verified lift",p,"range",int(w.min()),int(w.max()),
        "digest",hashlib.sha256(w.astype("<i8").tobytes()).hexdigest())

# A global generating set can avoid a 40384-square Smith form:
# include d*P*e_i for every i, where P is the rational zero projector.
# These contain d*K. For every p | d add an integer rank-334 system
# independently saturated at p. The resulting lattice is exactly K.
for p in map(int,sorted(factorint(d))):
    Q = p
    while Q*p*(1+334*(p//2)) < 2**52:
        Q *= p
    V = (B%Q).astype(np.float64)
    sample = roworder[:550].copy()
    levels = []
    digest = hashlib.sha256()
    while True:
        J,idx,R = rref(V[sample],p)
        L = np.setdiff1d(np.arange(334),J)
        if not len(L):
            break
        C = R[:,L].copy()
        C[C>p//2] -= p
        assert Q*(1+334*(p//2)) < 2**53
        D = V[:,L]-V[:,J] @ C.astype(float)
        bad = np.flatnonzero(np.any(D.astype(np.int64)%p != 0,axis=1))
        if len(bad):
            sample = np.unique(np.r_[sample,bad[:220]])
            continue
        for a in (J,L,C):
            digest.update(a.astype("<i4").tobytes())
        levels.append(len(J))
        Q //= p
        assert Q >= p, (p,levels)
        V[:,L] = np.remainder(D/p,Q)
        V[:,J] = np.remainder(V[:,J],Q)
        del D
    log("global saturation prime",p,"ranks",levels+[334],
        "index exponent removed",sum(334-r for r in levels),
        "operation digest",digest.hexdigest())
log("global generating set certified: d*P*e_i and the six local systems")
```
