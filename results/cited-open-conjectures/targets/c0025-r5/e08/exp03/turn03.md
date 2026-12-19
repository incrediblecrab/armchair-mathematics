```python
from pathlib import Path
from itertools import product
from collections import Counter
import numpy as np
from threadpoolctl import threadpool_limits

w, = [p.parent for p in Path.cwd().glob("ru4060-*/Hgens.npy")]
H = np.load(w/"Hgens.npy")
n = 4060
I = np.arange(n, dtype=np.uint16)
rng = np.random.default_rng(783)
A, B = 1, 1756

def transversal(gens, u):
    T = {u:I}
    pts = [u]
    for v in pts:
        for s in gens:
            z = int(s[v])
            if z not in T:
                T[z] = s[T[v]]
                pts.append(z)
    return T

def stabilizer(T, size):
    pts = list(T)
    gens = []
    base = np.array([1, 2, 3, 100, 1000, 1756, 2000, 3100, 4059])
    unit = tuple(map(int, base))
    seen = {unit}
    for _ in range(500):
        v = pts[int(rng.integers(len(pts)))]
        s = H[int(rng.integers(len(H)))]
        k = np.argsort(T[int(s[v])])[s[T[v]]].astype(np.uint16)
        if tuple(map(int, k[base])) in seen: continue
        gens.append(k)
        seen = {unit}
        orb = [unit]
        for el in orb:
            for g in gens:
                t = tuple(int(g[j]) for j in el)
                if t not in seen:
                    seen.add(t)
                    orb.append(t)
        assert len(seen) <= size
        if len(seen) == size:
            return np.array(gens)
    raise RuntimeError(("stabilizer generation", len(seen), size))

def orbital_data(u, size):
    T = transversal(H, u)
    K = stabilizer(T, size)
    np.save(w/("K%d.npy"%u), K)
    labels = np.full(n, 255, dtype=np.uint8)
    reps, sizes = [], []
    for v in range(n):
        if labels[v] != 255: continue
        k = len(reps)
        reps.append(v)
        orbit = [v]
        labels[v] = k
        for x in orbit:
            for g in K:
                y = int(g[x])
                if labels[y] == 255:
                    labels[y] = k
                    orbit.append(y)
        sizes.append(len(orbit))
    rows = np.empty((len(T),n), dtype=np.uint8)
    for v,t in T.items():
        rows[v-u,t] = labels
    print("root",u,"(orbital rep, length)",list(zip(reps,sizes)),flush=True)
    return labels, reps, sizes, rows

la,ra,sa,oa = orbital_data(A,20480)
lb,rb,sb,ob = orbital_data(B,15600)

# For fixed adjacent vertices the common-neighbour count is 730.
# For nonadjacent vertices it is 780. The two eigenvalues are 15 and -65.
def unions(reps,sizes,lo,hi,total,excluded):
    inds=[i for i,x in enumerate(reps) if lo<=x<hi and x!=excluded]
    for flags in product((0,1), repeat=len(inds)):
        if sum(b*sizes[i] for b,i in zip(flags,inds))==total:
            yield [i for b,i in zip(flags,inds) if b]

def options(reps,sizes,rows,u):
    onA,onB=(730,1024) if u==A else (780,975)
    for x,y in product(unions(reps,sizes,A,B,onA,u),unions(reps,sizes,B,n,onB,u)):
        incl=np.zeros(len(reps),dtype=bool)
        incl[x+y+([0] if u==A else [])]=True
        lo,hi=(A,B) if u==A else (B,n)
        if np.array_equal(incl[rows[0,lo:hi]],incl[rows[:,u]]):
            yield incl

oa_opts=list(options(ra,sa,oa,A))
ob_opts=list(options(rb,sb,ob,B))
def graphs():
    for a,b in product(oa_opts,ob_opts):
        if not np.array_equal(a[oa[0,B:]],b[ob[:,A]]): continue
        M=np.empty((n,n),dtype=bool)
        M[0]=False
        M[0,A:B]=True
        M[A:B]=a[oa]
        M[B:]=b[ob]
        assert np.array_equal(M,M.T) and not np.any(M.diagonal())
        for u in (A,B):
            want=np.where(M[u],730,780)
            want[u]=1755
            if not np.array_equal(M[M[u]].sum(axis=0),want): break
        else:
            yield M

def flip(M):
    # Synchronized equitable refinement. A hash collision can only defer
    # a split; the final permutation is checked against every graph edge.
    mat=M.astype(np.float64)
    random=np.random.default_rng(3276)
    weights=random.integers(1,2**30,size=n+1).astype(np.float64)
    def search(x,y):
        while True:
            k=x.max()+1
            X=np.stack((weights[x],weights[y]),axis=1)
            totals=(mat@X).astype(np.int64)
            sig=np.concatenate((totals[:,0]*8192+x,totals[:,1]*8192+y))
            _,inv=np.unique(sig,return_inverse=True)
            x,y=inv[:n],inv[n:]
            cnt=np.bincount(x,minlength=inv.max()+1)
            if not np.array_equal(cnt,np.bincount(y,minlength=len(cnt))):
                return None
            if len(cnt)==n:
                p=np.argsort(y)[x].astype(np.uint16)
                return p if np.array_equal(M,M[p][:,p]) else None
            if len(cnt)==k: break
        c=np.argmin(np.where(cnt>1,cnt,n+1))
        v=np.flatnonzero(x==c)[0]
        xx=x.copy()
        xx[v]=len(cnt)
        for z in np.flatnonzero(y==c):
            yy=y.copy()
            yy[z]=len(cnt)
            p=search(xx,yy)
            if p is not None: return p
        return None
    x=np.zeros(n,dtype=int); y=x.copy()
    x[[0,A]]=[1,2]; y[[A,0]]=[1,2]
    with threadpool_limits(limits=1):
        return search(x,y)

for j,M in enumerate(graphs(),1):
    print("strongly regular completion",j,flush=True)
    t=flip(M)
    if t is not None:
        assert t[0]==A and t[A]==0
        np.save(w/"Ru-extra.npy",t)
        np.save(w/"Ru-adj-packed.npy",np.packbits(M,axis=1))
        print("verified graph automorphism interchanging 0 and 1",flush=True)
        break
else:
    raise RuntimeError("no vertex-transitive completion")

def cycle_type(p):
    seen=bytearray(n)
    out=Counter()
    for i in range(n):
        if not seen[i]:
            k=0
            while not seen[i]:
                seen[i]=1; k+=1; i=int(p[i])
            out[k]+=1
    return tuple(sorted(out.items()))

from math import lcm
gens=[*H,t]
p=I
reps={}
for _ in range(6000):
    for j in rng.integers(len(gens),size=9):
        p=gens[j][p]
    if np.any(p==I): continue
    typ=cycle_type(p)
    if typ not in reps: reps[typ]=p
np.save(w/"Ru-zero-reps.npy",np.array(list(reps.values())))
print("sampled zero-fixed cycle types (not assumed to be classes):",flush=True)
for typ in sorted(reps,key=lambda s:(lcm(*(i for i,c in s)),s)):
    print(lcm(*(i for i,c in typ)),typ)
```
