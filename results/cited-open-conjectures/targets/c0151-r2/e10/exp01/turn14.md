```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import heapq, time
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import numpy as np
import sympy as sp

# Free all incidences of an independent block at once. For a feasible
# coloring (R,B) of the fixed core, that coloring has NO extension iff
# some free vertex x has BOTH a k-clique in N(x)∩R and a (4-k)-clique
# in N(x)∩B. One cut thus eliminates every coloring of the free block.
seeds = [int(s,16) for s in """
7d6fff868dcdf7 7bebf784cbef5f 7b8fff86cdcdf7 7badff86cdadf7 377ffbc748ef6f
555fff84ebef6f 7cf6ff868dedf7 7cf7ff86cdadb7 779fbf86c9eeef 77b7ff86cdac77
73b7ff86cdad77 7795ff86cdedf7 739ffb86cdedef 3fdbffc74ced77 4fd7ffc74cedf7
7758ff86ededf7 5d7cffc66dedf7 5bddfb86cdeddf 3ddefb86cdeddf 757efb86cdeddf
67fdfb86c9eedf 3ddff786cdadef 77bdfb86c9eedf 7cfffb8689eeef 5bfefb84cbef5f
3dfef7868dedef 3dbeff86cdadaf 77bffb86cdacef 73bffb86cdadef 7cdffb86c9eeef
39beff86cdadef 339fff86cdedef 79eff786c9eedf 3afffbc74ced6f 3fdfdfc74ced6f
3d9fffc74ced6f 77b7ffc669eeaf 3bafffc669efaf 597effc66dedef 4b5fffc74cedef
6cfdffc66dedaf 1fb7ef86cdadbf 5bfbfb84cbef5f 3fdbffc74ced1f 2fdbffc74ced9f
3bdbffc74ced5f 6cfffbc66dedaf 3d5cff86ededef 1abfffc669efaf 3dbeffc66dedaf
2ddeffc66dedef
""".split()]
ids = np.arange(1<<20,dtype=np.int32)
rng = np.random.default_rng(140162)
DEN = 32768
target = F(9,16)

def clique(A):
    h = len(A)
    d = np.zeros(1<<h,dtype=np.int8)
    adj = A@(1<<np.arange(h))
    for j in range(h):
        k = 1<<j
        d[k:2*k] = np.maximum(d[:k],1+d[ids[:k]&int(adj[j])])
    return d

def audit(A):
    d = clique(A)
    assert d[-1]==4 and np.triu(A[:4,:4],1).sum()==6
    assert not any(np.any((d<=k)&(d[::-1]<=4-k)) for k in (1,2))

def seed(t,m):
    A = np.zeros((t,t),dtype=np.int64)
    for k,(i,j) in enumerate(combinations(range(11),2)):
        A[i,j] = A[j,i] = m>>k&1
    for j in range(11,t):
        d = clique(A[:j,:j])
        s = 0
        for i in rng.permutation(j).tolist():
            if d[s|1<<i]<4:
                s |= 1<<i
                A[i,j] = A[j,i] = 1
    return A

def mask(A):
    return sum(int(A[i,j])<<k for k,(i,j) in enumerate(combinations(range(len(A)),2)))

def isolate(A,b):
    w = b*b
    n = int(w.sum())
    P = sp.Matrix((A*w).tolist()).charpoly().as_poly()
    roots = P.intervals(eps=sp.Rational(1,10**14))
    assert sum(m for _,m in roots)==len(A)
    pos = []
    for (a,z),m in roots:
        if z>0:
            assert a>=0
            pos.append((int(sp.floor(a*10**10)),int(sp.ceiling(z*10**10)),m))
    lo = F(sum(m*a*a for a,_,m in pos),10**20*n*n)
    hi = F(sum(m*z*z for _,z,m in pos),10**20*n*n)
    return lo,hi,pos

def witness(A,b,book):
    n = int(b@b)
    B = A*b[:,None]*b
    e,V = np.linalg.eigh(B/n)
    def gram(e):
        H = np.rint(DEN*V*np.sqrt(np.maximum(e,0))).astype(np.int64)
        return H@H.T
    G = gram(e)
    key = mask(A),tuple(b.tolist())
    if key not in book["seen"]:
        book["seen"].add(key)
        inner = int((G*B).sum())
        sq = lambda X:sum(int(x)**2 for x in X.flat)
        lo = F(max(0,inner)**2,n*n*sq(G))
        hi = F(sq(DEN**2*B+n*gram(-e)),n*n*DEN**4)
        assert lo<=hi
        if hi>=target:
            audit(A)
            l,u,roots = isolate(A,b)
            lo,hi = max(lo,l),min(hi,u)
            print("threshold isolation",hex(key[0]),(b*b).tolist(),roots,lo,hi,flush=True)
        if lo>book["lo"]:
            book.update(lo=lo,best=(A.copy(),b.copy()))
        book["hi"] = max(book["hi"],hi)
    return G

def bags(A,b,G,cap):
    T = A*G
    for i in rng.permutation(len(b)):
        old = int(b[i])
        num,den = int(b@T@b),int(b@b)
        slope = 2*int(T[i]@b)
        win,top,bot = old,num,den
        for u in range(1,cap+1):
            a,z = num+(u-old)*slope,den+u*u-old*old
            if a*bot>top*z:
                win,top,bot = u,a,z
        b[i] = win

def block(A,C,start,stats):
    t = len(A)
    free = [start]
    for i in rng.permutation(t).tolist():
        if i!=start and not A[i,free].any():
            free.append(i)
    core = [i for i in range(t) if i not in free]
    h,f = len(core),len(free)
    d = clique(A[np.ix_(core,core)])
    full = len(d)-1
    masks = ids[:full+1]
    coreanchors = sum(1<<j for j,i in enumerate(core) if i<4)
    colors = []
    for k in (1,2):
        ss = masks[(d<=k)&(d[::-1]<=4-k)]
        if k==2:
            ss = ss[ss<=full//2]
        if len(ss):
            colors.append((k,ss))
    rows,values = [],[]
    oldval = 0
    for v in free:
        req = coreanchors if v<4 else 0
        can = (d<4)&((masks&req)==req)
        coeff = (h*f+1)*C[v,core]+1
        val = np.zeros(len(d),dtype=np.int64)
        dom = np.zeros(len(d),dtype=bool)
        for j,c in enumerate(coeff):
            k = 1<<j
            val[k:2*k] = val[:k]+c
            if c>=0:
                a = dom.reshape(-1,2*k)
                a[:,:k] |= can.reshape(-1,2*k)[:,k:]
        old = int(A[v,core]@(1<<np.arange(h)))
        assert can[old]
        oldval += int(val[old])
        r = masks[can&~dom]
        ix = np.argsort(-val[r],kind="stable")
        rows.append(r[ix])
        values.append(val[r[ix]])
    stats["block solves"] += 1
    stats["multirow solves"] += f>=2
    stats["max free rows"] = max(stats["max free rows"],f)
    stats["core admits coloring"] += bool(colors)
    # The upper bound at a branch node is attained by choosing its best
    # row independently at each vertex. Branches partition the surviving
    # solutions by the FIRST free vertex blocking a separated coloring.
    def first(s):
        return (s&-s).bit_length()-1
    avail = tuple((1<<len(r))-1 for r in rows)
    top = sum(int(a[0]) for a in values)
    if top<=oldval:
        return
    queue = [(-top,0,avail)]
    ticket = 0
    cuts = {}
    for step in range(2400):
        if not queue:
            return
        ub,_,state = heapq.heappop(queue)
        stats["bound nodes"] += 1
        opt = [int(rows[j][first(s)]) for j,s in enumerate(state)]
        bad = None
        for k,ss in colors:
            unblocked = ss
            for r in opt:
                unblocked = unblocked[(d[unblocked&r]<k)|(d[(full^unblocked)&r]<4-k)]
                if not len(unblocked):
                    break
            if len(unblocked):
                bad = k,int(unblocked[0])
                break
        if bad is None:
            assert -ub>oldval
            for v,r in zip(free,opt):
                A[v,core] = A[core,v] = (r>>np.arange(h))&1
            stats["optimal changes"] += 1
            return
        if bad not in cuts:
            k,s = bad
            cuts[bad] = tuple(int.from_bytes(np.packbits(
                (d[r&s]>=k)&(d[r&(full^s)]>=4-k),bitorder="little"),"little")
                for r in rows)
            stats["separated core colorings"] += 1
        st = list(state)
        for j,c in enumerate(cuts[bad]):
            yes,no = st[j]&c,st[j]&~c
            if yes:
                st[j] = yes
                score = sum(int(val[first(s)]) for val,s in zip(values,st))
                if score>oldval:
                    ticket += 1
                    heapq.heappush(queue,(-score,ticket,tuple(st)))
            if not no:
                break
            st[j] = no
    stats["node cap, retained old feasible state"] += 1

for cap in (4,10,24):
    book = dict(seen=set(),lo=F(0),hi=F(0))
    stats = Counter()
    for t in (14,17,20):
        tic = time.monotonic()
        trials = 0
        for ix in rng.permutation(len(seeds)):
            if time.monotonic()-tic>23:
                break
            A = seed(t,seeds[ix])
            b = rng.integers(1,cap+1,t,dtype=np.int64)
            if trials%4==0:
                b[:] = max(1,cap//2)
            elif trials%4==1:
                b[4:] = 1
                b[:4] = cap
            audit(A)
            # One exploratory PSD witness, then alternate full independent
            # block optimizations, exact integer-bag steps and spectral refits.
            H = rng.integers(-12,13,(t,5),dtype=np.int64)
            C = (H@H.T)*b[:,None]*b
            for s in rng.permutation(t)[:3]:
                block(A,C,int(s),stats)
            for _ in range(6):
                prev = mask(A),tuple(b.tolist())
                G = witness(A,b,book)
                C = G*b[:,None]*b
                for s in rng.permutation(t).tolist():
                    block(A,C,s,stats)
                G = witness(A,b,book)
                bags(A,b,G,cap)
                if prev==(mask(A),tuple(b.tolist())):
                    break
            audit(A)
            witness(A,b,book)
            trials += 1
        print("bag root cap",cap,"types",t,"finished starts",trials,flush=True)
    A,b = book["best"]
    lo,hi,pos = isolate(A,b)
    n = int(b@b)
    print("cap",cap,"distinct states",len(book["seen"]),dict(stats),
          "max s+/n² enclosure, endpoints / 1e9",
          int(book["lo"]*10**9),int(-(-book["hi"]*10**9//1)),
          "best types / mask / bags",len(A),hex(mask(A)),(b*b).tolist(),
          "n",n,"positive intervals / 1e10 with multiplicities",pos,
          "D endpoints / 1e6",int((target-hi)*n*n*10**6//1),
          int(-(-(target-lo)*n*n*10**6//1)),flush=True)
```
