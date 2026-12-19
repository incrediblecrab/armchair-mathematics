```python
from collections import Counter
from hashlib import sha256
from itertools import combinations
from time import monotonic
import numpy as np
from scipy.optimize import linear_sum_assignment

start = monotonic()
I = np.arange(25,dtype=np.uint8)
A = np.array([[(x%5+y%5)%5+5*((x//5+y//5)%5) for y in range(25)]
              for x in range(25)],dtype=np.uint8)
M = np.array([[(x%5*(y%5)+2*(x//5)*(y//5))%5+
               5*((x%5*(y//5)+(x//5)*(y%5))%5) for y in range(25)]
              for x in range(25)],dtype=np.uint8)
u,v = np.array(list(combinations(range(25),2))).T
N = np.arange(300)
T = np.tile(I,(300,1))
T[N,u],T[N,v] = v,u
neg = np.argmax(A==0,axis=1)
d,m = A[v,neg[u]],M[3,A[u,v]]
a = np.argmax(M==1,axis=1)[M[d,d]]
H = M[a[:,None],A[I,m[:,None]]]
HI = np.argsort(H,axis=1).astype(np.uint8)
edge = np.zeros((25,25),dtype=np.int16)
edge[u,v] = edge[v,u] = N
act = edge[H[:,u],H[:,v]]
def conj(p,hs):
    return np.take_along_axis(H[hs],p[HI[hs]],axis=1)
K = np.flatnonzero((a==1)|(a==4))
clvals,cl = np.unique(np.minimum(a,neg[a]),return_inverse=True)
gr = np.array([np.flatnonzero(cl==r)[0] for r in range(6)])
target = np.searchsorted(clvals,np.minimum(M[a[gr,None],a],neg[M[a[gr,None],a]]))
# Canonical edge for each K-orbit. Each edge has two transporters to it.
canon = act[K].min(axis=0)
cs = np.unique(canon)
toC = np.array([np.flatnonzero(act[K,k]==canon[k]) for k in N])
assert len(K)==50 and toC.shape==(300,2) and len(cs)==12
assert len(set(map(bytes,H)))==300 and np.all(np.sum(H[:,u]>H[:,v],axis=1)%2==0)
Y = M[5]
assert np.sum(Y[u]>Y[v])%2==1
minmove = min(np.count_nonzero(h!=I) for h in H if np.any(h!=I))

D = {bytes(t):k for k,t in enumerate(T)}
fiber = {c:[bytes(T[c])] for c in cs}
rows = {bytes(I)}
orbit_count = 2
rng = np.random.Generator(np.random.PCG64(250305))
BAD = 1<<43
def install(q,k):
    for p,l in zip(q,act[K,k]):
        b = bytes(p)
        if b not in D:
            D[b] = int(l)
            if l==canon[l]:
                fiber[l].append(b)
        else:
            assert D[b]==l

def mat(raw):
    return np.frombuffer(b''.join(raw),dtype=np.uint8).reshape(-1,25)

def valid(p,q,ks,prior):
    # q contains p^g for g in K. Only two images can have a given
    # canonical edge; compare there to detect every same-phase collision.
    stab = np.all(q==p,axis=1)
    ok = np.all(act[K[stab]][:,ks]==ks,axis=0)
    f = q[toC[ks]]
    dist = np.count_nonzero(f[:,0]!=f[:,1],axis=1)
    ok &= (dist==0)|(dist>4)
    for c in np.unique(canon[ks]):
        js = np.flatnonzero(ok & (canon[ks]==c))
        if len(js):
            ds = np.count_nonzero(f[js,:,None,:]!=prior[c],axis=3)
            ok[js] &= np.all(ds>4,axis=(1,2))
    return ok

def exceptional(p,img):
    loc = {}
    blocks = []
    for z in img:
        if bytes(z) not in loc:
            q = conj(z,K)
            for x in q:
                loc[bytes(x)] = len(blocks)
            blocks.append((z,q))
    prior = {c:mat(fiber[c]) for c in cs}
    options = []
    for z,q in blocks:
        dest = np.array([loc[bytes(x)] for x in conj(z,N)])
        ok = valid(z,q,N,prior)
        options.append([(int(k),int(dest[k])) for k in N[ok]])
    ix = sorted(range(len(blocks)),key=lambda i:len(options[i]))
    for attempt in range(100):
        used = set()
        local = {c:[] for c in cs}
        sol = []
        for i in ix:
            z,q = blocks[i]
            for j in rng.permutation(len(options[i])):
                k,b = options[i][j]
                if b in used:
                    continue
                f = q[toC[k]]
                c = canon[k]
                if local[c] and np.any(np.count_nonzero(f[:,None,:]!=np.array(local[c]),axis=2)<=4):
                    continue
                sol.append((q,k))
                used.add(b)
                local[c].extend(f)
                break
            else:
                break
        if len(sol)==len(blocks):
            for q,k in sol:
                install(q,k)
            return True
    return False

def extend(w):
    global orbit_count
    W = conj(w,N)
    assert len(set(map(bytes,W)))==300
    P = w[T]
    visited = set()
    regular = []
    core = 0
    for p in P:
        b = bytes(p)
        if b in D or b in visited:
            continue
        img = conj(p,N)
        orbit = set(map(bytes,img))
        assert not any(x in D for x in orbit)
        visited.update(orbit)
        if len(orbit)==300 and sum(bytes(z) in orbit for z in P)==1:
            regular.append(p)
        else:
            if not exceptional(p,img):
                print("exceptional matching stall",flush=True)
                return False
            core += 1
    n = len(regular)
    avail = np.ones((6,300),dtype=bool)
    for r in range(6):
        fixed = [D[bytes(p)] for p in W[gr[r]][T] if bytes(p) in D]
        assert len(set(fixed))==len(fixed)==300-n
        avail[r,fixed] = False
    deg = np.array([np.bincount(target[r,avail[r]],minlength=6) for r in range(6)])
    assert np.all(deg.sum(axis=0)==n) and np.all(deg.sum(axis=1)==n)
    print("new exceptional / regular double cosets:",core,n,
          "quotient-degree range:",deg.min(),deg.max(),flush=True)
    # First factor the 6-by-6 quotient multigraph. Each regular
    # double coset receives a permutation of the six opposite K-orbits.
    sched = np.zeros((n,6),dtype=int)
    for i in rng.permutation(n):
        co = rng.integers(0,1<<25,(6,6),dtype=np.int64)
        co[deg==0] = BAD
        rr,jj = linear_sum_assignment(co)
        assert np.all(deg[rr,jj]>0)
        deg[rr,jj] -= 1
        sched[i] = jj
    repairs = 0
    for r in range(6):
        for j in range(6):
            ix = np.flatnonzero(sched[:,r]==j)
            ks = np.flatnonzero(avail[r] & (target[r]==j))
            assert len(ks)==len(ix)
            if not len(ix):
                continue
            prior = {c:mat(fiber[c]) for c in np.unique(canon[ks])}
            qq = []
            ok = []
            for i in ix:
                p = H[gr[r]][regular[i][HI[gr[r]]]]
                q = conj(p,K)
                qq.append(q)
                ok.append(valid(p,q,ks,prior))
            ok = np.array(ok)
            for attempt in range(8):
                cost = rng.integers(0,1<<26,ok.shape,dtype=np.int64)
                cost[~ok] = BAD
                for it in range(150):
                    rr,jj = linear_sum_assignment(cost)
                    if np.any(cost[rr,jj]==BAD):
                        break
                    sel = ks[jj]
                    cut = set()
                    for c in np.unique(canon[sel]):
                        ii = np.flatnonzero(canon[sel]==c)
                        f = np.array([qq[i][toC[sel[i]]] for i in ii]).reshape(-1,25)
                        x,y = np.triu_indices(len(f),1)
                        hit = (x//2!=y//2)&(np.count_nonzero(f[x]!=f[y],axis=1)<=4)
                        for l,h in zip(ii[x[hit]//2],ii[y[hit]//2]):
                            if l not in cut and h not in cut:
                                cut.add((l,h)[rng.integers(2)])
                    if not cut:
                        break
                    for i in cut:
                        cost[i,jj[i]] = BAD
                    repairs += len(cut)
                else:
                    continue
                if np.all(cost[rr,jj]<BAD) and not cut:
                    break
            else:
                print("quotient fiber matching stall (not UNSAT):",
                      r,j,len(ix),min(ok.sum(axis=1)),flush=True)
                return False
            for q,k in zip(qq,sel):
                install(q,k)
    rows.update(map(bytes,W))
    orbit_count += core+n
    print("completed orbit; duplicate cuts, elapsed seconds:",repairs,round(monotonic()-start,1),flush=True)
    return True

def verify():
    right = set()
    maxsupp = 0
    groups = [[] for _ in N]
    for b,k in D.items():
        p = np.frombuffer(b,dtype=np.uint8)
        right.add(bytes(H[k][p[HI[k]]]))
        groups[k].append(b)
        maxsupp = max(maxsupp,int(np.count_nonzero(p!=I)))
    assert right==set(D)
    assert 2*(maxsupp+2)<minmove
    mindist = 25
    for c in cs:
        ps = mat(groups[c])
        assert set(groups[c])==set(fiber[c])
        for off in range(0,len(ps),32):
            ds = np.count_nonzero(ps[off:off+32,None,:]!=ps,axis=2)
            ds[ds==0] = 25
            mindist = min(mindist,int(ds.min()))
        for k in np.flatnonzero(canon==c):
            g = K[toC[k,0]]
            qs = mat(groups[k])
            assert set(map(bytes,H[g][qs[:,HI[g]]]))==set(groups[c])
    assert mindist>=5
    for b in rows:
        w = np.frombuffer(b,dtype=np.uint8)
        assert len({D[bytes(p)] for p in w[T]})==300
    digest = sha256(b''.join(b+D[b].to_bytes(2,'little') for b in sorted(D))).hexdigest()
    print("CERT full double cosets / centers / distinct T-products / complete rows each way:",
          orbit_count,len(D),300*len(D),len(rows),flush=True)
    print("min within-phase Hamming / max sparse center support / min affine support / sha256:",
          mindist,maxsupp,minmove,digest,flush=True)

for cyc in [[(0,1,2)],[(0,1,5)],[(19,20),(22,24)]]:
    if monotonic()-start>160:
        break
    w = I.copy()
    for c in cyc:
        w[list(c)] = list(c[1:]+c[:1])
    print("trying",cyc,flush=True)
    if not extend(w):
        break
    verify()
```
