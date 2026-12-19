```python
import itertools, math
from functools import lru_cache
import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import connected_components
from sympy import prevprime

def parts(n, k):
    if not n:
        yield ()
    for j in range(min(n,k), 0, -1):
        for u in parts(n-j,j):
            yield (j,)+u

I = tuple(range(8))
def code(a):
    a = np.array(a,dtype=np.uint32).reshape(-1,8)
    for k in (1,2,4):
        b = a.reshape(-1,2,k)
        f = b[:,0,0] > b[:,1,0]
        b[f] = b[f,::-1,:]
    return a @ (8**np.arange(7,-1,-1,dtype=np.uint32))
codes = np.unique(code(list(itertools.permutations(I))))
trees = np.array([[(int(c) >> (3*i)) & 7 for i in reversed(I)] for c in codes])
m = len(trees)
@lru_cache(None)
def act(r):
    return np.searchsorted(codes,code(np.array(r)[trees])).astype(np.int32)
def generators(t):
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
def standard(t):
    g = list(range(16))
    b = 0
    for k in t:
        for i in range(k):
            g[2*(b+i)+1] = 2*(b+(i-1)%k)+1
        b += k
    return g
def norm(g):
    inv = [0]*16
    for i,x in enumerate(g):
        inv[x] = i
    seen, cycles = set(), []
    for i in I:
        if i not in seen:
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
    edges = [(act(l)[:,None]*m+act(r)[None,:]).ravel() for l,r in generators(t)]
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
    masses.extend(sz.astype(np.int64)*2**30//aut)

blocks, flags = [],[]
for t in types:
    x,y = reps[t]
    g = standard(t)
    rq = np.argsort(trees[y],axis=1)//2
    inputs = (2*trees[x][:,:,None]+np.arange(2)).reshape(-1,16)
    qs = np.take_along_axis(rq,np.array(g)[inputs]//2,axis=1).reshape(-1,4,4)
    flags.extend(np.all(qs == qs[:,:,:1],axis=(1,2)))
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
flag = np.array(flags)
W = A.multiply(mass[:,None]).tocsr()
assert (N,A.nnz) == (40384,2715894) and np.all(A.sum(axis=1) == 120)
assert mass.sum() == math.factorial(16) and (W != W.T).nnz == 0
assert mass[flag].sum() == 24**5
del W, blocks

sources = np.zeros((N,5),dtype=np.int64)
natural = int(np.searchsorted(codes,code([I])[0]))
for j,(ti,x,y) in enumerate([(9,48,75),(7,46,49),(7,49,142),(7,76,28)]):
    t = types[ti]
    g = standard(t)
    R = np.argsort(trees[y])
    perm = [int(2*R[g[2*c+s]//2]+g[2*c+s]%2) for c in trees[x] for s in (0,1)]
    u,l,r = norm(perm)
    index = maps[u][act(l)[natural],act(r)[natural]]
    assert index == maps[t][x,y] and sorted(perm) == list(range(16))
    sources[index,j] = 1
    print("g"+str(j+1),"(images of 0 through 15):",perm)
sources[:,-1] = flag

# Avoid both privately ordered orbit indices and any possible single-prime
# wrap: reconstruct the five exact dP columns by CRT and a norm bound.
es = sorted({sum(a*(a-1)//2-i*a for i,a in enumerate(lam))
             for lam in parts(16,16)}-{0})
dims = (404250,168168,928746,448448,448448,250250,24024)
d = math.factorial(16)//math.gcd(math.factorial(16),*dims)
q1,q2 = int(prevprime(2**45)),1009
F = A.astype(float)
def residue(q):
    s = d*pow(math.prod(-e for e in es)%q,-1,q)%q
    V = sources.astype(float)*(s-q*(s>q//2))
    for e in es:
        U = F @ V
        U -= e*V
        U -= np.rint(U/q)*q
        V = U
    return V.astype(np.int64)
a,b = residue(q1),residue(q2)
h = (b-a%q2)*pow(q1,-1,q2)%q2
raw = a+q1*h
raw = (raw+(q1*q2)//2)%(q1*q2)-(q1*q2)//2
# P is an orthogonal projector for the mass-weighted inner product.
# Thus |d*P f(i)|^2 <= d^2 * sum_j mass[j]*f(j)^2 / mass[i].
bound2 = d*d*int((mass @ (sources*sources)).max())//int(mass.min())
assert (q1*q2//2)**2 > bound2
assert not np.any(A @ raw)
div = np.gcd.reduce(np.abs(raw),axis=0)
Z = raw//div
print("d =",d,"column gcds of dP =",div.tolist())
v3 = Z[:,0]+Z[:,1]+Z[:,2]-Z[:,3]
v5 = 2*Z[:,4]
for p,v in [(3,v3),(5,v5)]:
    assert 120*int(np.max(np.abs(v))) < 2**63
    assert np.all(A @ v == 0) and np.all(v%p == 1)
    print("p, min, max, distinct values, nonzero residuals, wrong residues:",
          p,int(v.min()),int(v.max()),len(np.unique(v)),
          int(np.count_nonzero(A @ v)),int(np.count_nonzero(v%p != 1)))
```
