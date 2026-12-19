```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import perm
from time import monotonic
import numpy as np

# Both sides arbitrary 11-vertex disks; all five-vertex boundary paths.
# Coordinates 0,...,4 are in glued order; reflect the second disk.
start = monotonic()

def generate(m,t):
    if m == 2:
        if not t:
            yield ()
        return
    for q in range(1,m-1):
        for j in range(t+1):
            L = (*range(q+1), *range(m,m+j))
            R = (*range(q,m), *range(m+j,m+t))
            for a in disks(q+1,j):
                fa = ((0,q,m-1),) + tuple(tuple(L[v] for v in f) for f in a)
                for b in disks(m-q,t-j):
                    yield fa + tuple(tuple(R[v] for v in f) for f in b)
    if t:
        for a in disks(m+1,t-1):
            if not any(0 in f and m-1 in f for f in a):
                yield ((0,m-1,m),) + a

@lru_cache(None)
def small(m,t):
    return tuple(generate(m,t))

def disks(m,t):
    return small(m,t) if m+t<=9 else generate(m,t)

def faces():
    for m in range(5,12):
        yield from disks(m,11-m)

def adj(F,n):
    N = [0]*n
    for f in F:
        z = sum(1<<v for v in f)
        for v in f:
            N[v] |= z^(1<<v)
    return N

pool = tuple(range(2048))
chords = [(i,j) for i,j in combinations(range(5),2) if j>i+1]
Ns,cs = [],bytearray()
for F in faces():
    N = adj(F,11)
    Ns.append(tuple(pool[z] for z in N[:5]+sorted(N[5:],key=int.bit_count)))
    cs.append(sum(1<<k for k,(i,j) in enumerate(chords) if N[i]&(1<<j)))
cs = np.frombuffer(cs,dtype=np.uint8)
assert len(Ns)==577468
print("marked disks",len(Ns),"chord groups",len(np.unique(cs)),flush=True)

words = [w for w in product(range(4),repeat=5) if w[0]==0 and
         all(w[i]<=1+max(w[:i]) for i in range(1,5))]
words.sort(key=lambda w:(sum(w[i]==w[i+1] for i in range(4)),
                         sum(w[i]==w[i+2] for i in range(3)),-len(set(w)),w))
H = (1,5,25,125,625)
unit = (1<<3125)-1
ideal = [0]*3125
for row in product(range(5),repeat=5):
    down = [range(5) if t==4 else (0,t) if t else (0,) for t in row]
    ideal[sum(a*b for a,b in zip(row,H))] = sum(
        1<<sum(a*b for a,b in zip(s,H)) for s in product(*down))
slices = [sum(1<<j for j in range(3125) if (j//h)%5==0) for h in H]
def opposite(s):
    for h,mask in zip(H,slices):
        u,a,b,c,z = [(s>>(j*h))&mask for j in range(5)]
        s = z | ((b|c|z)<<h) | ((a|c|z)<<(2*h)) | ((a|b|z)<<(3*h)) | ((u|a|b|c|z)<<(4*h))
    return s

def pack(x):
    return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')

I = np.arange(4096,dtype=np.uint16)
private = [((I>>(2*i))&3).astype(np.uint8) for i in range(6)]
M = np.zeros((64,4096),dtype=np.uint8)
for s in range(1,64):
    b = s&-s
    M[s] = M[s^b] | np.left_shift(np.uint8(1),private[b.bit_length()-1])
pc = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
U = (1<<4096)-1

@lru_cache(None)
def good(s,g,r):
    return pack(pc[M[s]|g]>=r)

@lru_cache(None)
def axis(s,g,c):
    z = M[s]|g
    hi = pack(pc[z]>=3)
    lo = pack(z==(1<<c))
    mid = [pack(z==((1<<c)|(1<<j))) for j in range(4) if j!=c]
    return (hi,*(hi|a for a in mid),lo,*(lo|a for a in mid))

@lru_cache(None)
def engine(i):
    w = words[i]
    known = [0]*32
    for s in range(1,32):
        b = s&-s
        known[s] = known[s^b] | (1<<w[b.bit_length()-1])
    ok = [good(s>>5,known[s&31],min(3,s.bit_count())) for s in range(2048)]
    def axes(h):
        return [axis(s>>5,known[s&31],w[h]) if s&(1<<h) else None for s in range(2048)]
    a0,a1,a2,a3,a4 = map(axes,(1,0,1,2,3))
    def sig(N):
        S = U
        for v in N[5:]:
            S &= ok[v]
            if not S:
                return 0
        A = a0[N[0]],a1[N[1]],a2[N[2]],a3[N[3]],a4[N[4]]
        if S & A[0][0] & A[1][0] & A[2][0] & A[3][0] & A[4][0]:
            return unit
        rows = 0
        while S:
            W = D = S
            idx = 0
            for h,ax in zip(H,A):
                if (v := W&ax[0]):
                    W = v
                    idx += 4*h
                elif (v := W&ax[1]):
                    W = v
                    D &= ax[5]
                    idx += h
                elif (v := W&ax[2]):
                    W = v
                    D &= ax[6]
                    idx += 2*h
                elif (v := W&ax[3]):
                    W = v
                    D &= ax[7]
                    idx += 3*h
                else:
                    D &= ax[4]
            assert D
            S ^= D
            rows |= ideal[idx]
        return rows
    return sig

# Column for one canonical seam word. Its identifiers denote exact
# join-equivalence profiles, not independent per-vertex possibilities.
columns = {}
def column(i):
    if i not in columns:
        f,ids = engine(i),{}
        arr = np.fromiter((ids.setdefault(f(N),len(ids)) for N in Ns),np.int32,len(Ns))
        sigs = list(ids)
        @lru_cache(64)
        def rejects(j):
            d = opposite(sigs[j])
            bad = np.fromiter((not (s&d) for s in sigs),bool,len(sigs))
            return pack(bad[arr])
        columns[i] = arr,rejects
    return columns[i]

def recover(x,y):
    fs = {}
    for j,F in enumerate(faces()):
        if j==x or j==y:
            fs[j] = F
        if x in fs and y in fs:
            return fs[x],fs[y]

def independent(x,y):
    from pysat.solvers import Solver
    import networkx as nx
    F,G = recover(x,y)
    G2 = tuple(tuple(v if v<5 else v+6 for v in f) for f in G)
    N = adj(F+G2,17)
    edges = Counter(e for f in F+G2 for e in combinations(sorted(f),2))
    graph = nx.Graph(list(edges))
    rim = nx.Graph([e for e,d in edges.items() if d==1])
    assert set(edges.values())=={1,2} and 17-len(edges)+len(F)+len(G)==1
    assert nx.check_planarity(graph)[0] and nx.is_biconnected(graph)
    assert nx.is_connected(rim) and all(d==2 for _,d in rim.degree())
    X = lambda v,k:1+4*v+k
    with Solver(name='g3') as sol:
        for v in range(17):
            sol.add_clause([X(v,k) for k in range(4)])
            for j,k in combinations(range(4),2):
                sol.add_clause([-X(v,j),-X(v,k)])
            for T in combinations(range(4),min(3,N[v].bit_count())-1):
                sol.add_clause([X(u,k) for u in range(17) if N[v]&(1<<u)
                                for k in range(4) if k not in T])
        if not sol.solve():
            return dict(unrestricted_valid_colorings=0,bounded_faces=F+G2)
        model = set(sol.get_model())
        c = [next(k for k in range(4) if X(v,k) in model) for v in range(17)]
        seen = [len({c[u] for u in range(17) if N[v]&(1<<u)}) for v in range(17)]
        assert all(t>=min(3,d.bit_count()) for t,d in zip(seen,N))
        return dict(sides=(F,G),coloring=''.join(map(str,c)),neighbor_color_counts=seen,deficit=0)

@lru_cache(8192)
def single(i,j):
    return engine(i)(Ns[j])

hist = Counter()
hard = (-1,None,None)
def passed(i,count,x,y):
    global hard
    hist[i] += count
    if i>hard[0]:
        hard = (i,x,y)

class Budget(Exception):
    pass

def resolve(i,left,Y):
    if monotonic()-start>252:
        raise Budget
    nx,ny = left.bit_count(),len(Y)
    if i==len(words):
        x,y = (left&-left).bit_length()-1,int(Y[0])
        print("EMPTY JOIN",x,y,independent(x,y),flush=True)
        raise SystemExit
    if i not in columns and nx*ny<=64:
        rem = left
        while rem:
            b = rem&-rem
            rem ^= b
            x = b.bit_length()-1
            for yy in Y:
                y = int(yy)
                for k in range(i,len(words)):
                    if single(k,x) & opposite(single(k,y)):
                        passed(k,1,x,y)
                        break
                else:
                    print("EMPTY JOIN",x,y,independent(x,y),flush=True)
                    raise SystemExit
        return
    ids,rejects = column(i)
    if ny==1:
        groups = ((int(ids[Y[0]]),Y),)
    else:
        vals = ids[Y]
        order = np.argsort(vals,kind='stable')
        vals = vals[order]
        parts = np.split(Y[order],np.flatnonzero(vals[1:]!=vals[:-1])+1)
        groups = ((int(ids[ys[0]]),ys) for ys in parts)
    for j,ys in groups:
        rem = left & rejects(j)
        if rem!=left:
            a = left^rem
            passed(i,(nx-rem.bit_count())*len(ys),(a&-a).bit_length()-1,int(ys[0]))
        if rem:
            resolve(i+1,rem,ys)

cc = Counter(cs.tolist())
total = sum(a*b for h,a in cc.items() for j,b in cc.items() if not h&j)
finished = []
try:
    for ch,ct in cc.most_common():
        before = sum(hist.values())
        X = pack((cs&ch)==0)
        resolve(0,X,np.flatnonzero(cs==ch).astype(np.int32))
        assert sum(hist.values())-before==ct*X.bit_count()
        finished.append(ch)
        print("completed chord group",ch,"ordered pairs certified",sum(hist.values()),
              "columns built",len(columns),"secs",round(monotonic()-start,1),flush=True)
except Budget:
    pass
done = sum(hist.values())
if len(finished)==len(cc):
    assert done==total
print(dict(eligible_ordered=total,ordered_certified=done,
           eligible_unordered=(total+cc[0])//2,
           complete=(done==total),max_index_of_first_feasible_word=hard[0]+1),flush=True)

_,x,y = hard
def raw(N,w):
    # N's off-seam neighborhoods were sorted as constraints, not relabeled.
    cb = [np.full(4096,1<<v,dtype=np.uint8) for v in w] + [1<<v for v in private]
    masks = [np.bitwise_or.reduce([cb[k] for k in range(11) if s&(1<<k)]) for s in N]
    take = np.logical_and.reduce([pc[masks[k]]>=min(3,N[k].bit_count()) for k in range(5,11)])
    z = sum(masks[k][take].astype(np.uint32)<<(4*k) for k in range(5))
    return np.unique(z,return_counts=True)

z = np.arange(1<<20,dtype=np.uint32)
ok = np.logical_and.reduce([pc[(z>>(4*k))&15]>=3 for k in range(5)])
support = {}
for w in words:
    L,l = raw(Ns[x],w)
    R,r = raw(Ns[y],w)
    count = perm(4,len(set(w)))*sum(int(b)*int(r[ok[a|R]].sum()) for a,b in zip(L,l))
    if count:
        support[''.join(map(str,w))] = count
assert next(iter(support))==''.join(map(str,words[hard[0]]))
print(dict(example_unrestricted_count=sum(support.values()),counts_by_seam_type=support,
           independent=independent(x,y)),flush=True)
```
