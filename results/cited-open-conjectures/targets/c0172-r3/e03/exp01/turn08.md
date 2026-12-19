```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import numpy as np

# Finish the missing arbitrary-disk cases through side order 11, and find
# the smallest menu of four-vertex seam words that certifies every join.
start = monotonic()
def gen(m,t):
    if m==2:
        if not t:
            yield ()
        return
    for q in range(1,m-1):
        for j in range(t+1):
            L = (*range(q+1),*range(m,m+j))
            R = (*range(q,m),*range(m+j,m+t))
            for a in disks(q+1,j):
                fa = ((0,q,m-1),)+tuple(tuple(L[v] for v in f) for f in a)
                for b in disks(m-q,t-j):
                    yield fa+tuple(tuple(R[v] for v in f) for f in b)
    if t:
        for a in disks(m+1,t-1):
            if not any(0 in f and m-1 in f for f in a):
                yield ((0,m-1,m),)+a

@lru_cache(None)
def small(m,t):
    return tuple(gen(m,t))

def disks(m,t):
    return small(m,t) if m+t<=9 else gen(m,t)

def faces(n):
    for m in range(4,n+1):
        yield from disks(m,n-m)

def adj(F,n):
    N = [0]*n
    for f in F:
        z = sum(1<<v for v in f)
        for v in f:
            N[v] |= z^(1<<v)
    return N

pool = tuple(range(2048))
Ns,cc,nn = [],bytearray(),bytearray()
bounds = {}
for n in (9,10,11):
    lo = len(Ns)
    for F in faces(n):
        N = adj(F,n)
        Ns.append(tuple(pool[s] for s in N[:4]+sorted(N[4:],key=int.bit_count)))
        cc.append(sum(1<<i for i,(v,u) in enumerate(((0,2),(0,3),(1,3))) if N[v]&(1<<u)))
        nn.append(n)
    bounds[n] = lo,len(Ns)
cs = np.frombuffer(cc,dtype=np.uint8)
ns = np.frombuffer(nn,dtype=np.uint8)
print("four-vertex path catalog sizes",{n:r-l for n,(l,r) in bounds.items()},flush=True)

words = [w for w in product(range(4),repeat=4)
         if w[0]==0 and all(w[i]<=1+max(w[:i]) for i in range(1,4))]
words.sort(key=lambda w:(sum(w[i]==w[i+1] for i in range(3)),
                         sum(w[i]==w[i+2] for i in range(2)),-len(set(w)),w))
def names(ids):
    return [''.join(map(str,words[i])) for i in ids]

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')

H = (1,5,25,125)
unit = (1<<625)-1
ideal = [0]*625
for row in product(range(5),repeat=4):
    down = [range(5) if t==4 else (0,t) if t else (0,) for t in row]
    ideal[sum(a*b for a,b in zip(row,H))] = sum(
        1<<sum(a*b for a,b in zip(s,H)) for s in product(*down))
slices = [sum(1<<j for j in range(625) if (j//h)%5==0) for h in H]
@lru_cache(4096)
def opposite(s):
    for h,mask in zip(H,slices):
        u,a,b,c,z = [(s>>(j*h))&mask for j in range(5)]
        s = z | ((b|c|z)<<h) | ((a|c|z)<<(2*h)) | ((a|b|z)<<(3*h)) | ((u|a|b|c|z)<<(4*h))
    return s

pc = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
@lru_cache(None)
def engine(n):
    k = n-4
    I = np.arange(4**k,dtype=np.uint32)
    M = np.zeros((1<<k,len(I)),dtype=np.uint8)
    for s in range(1,1<<k):
        b = s&-s
        M[s] = M[s^b] | np.left_shift(np.uint8(1),((I>>(2*(b.bit_length()-1)))&3).astype(np.uint8))
    U = (1<<len(I))-1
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
    def forword(i):
        w = words[i]
        known = [0]*16
        for s in range(1,16):
            b = s&-s
            known[s] = known[s^b] | (1<<w[b.bit_length()-1])
        ok = [good(s>>4,known[s&15],min(3,s.bit_count())) for s in range(1<<n)]
        axes = [[axis(s>>4,known[s&15],w[h]) if s&(1<<h) else None for s in range(1<<n)]
                for h in (1,0,1,2)]
        a0,a1,a2,a3 = axes
        def signature(N):
            S = U
            for v in N[4:]:
                S &= ok[v]
                if not S:
                    return 0
            A = a0[N[0]],a1[N[1]],a2[N[2]],a3[N[3]]
            if S & A[0][0] & A[1][0] & A[2][0] & A[3][0]:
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
                rows |= ideal[idx]
                S ^= D
            return rows
        return signature
    return forword

columns = {}
def column(i):
    if i not in columns:
        ids = {}
        arr = np.empty(len(Ns),dtype=np.int32)
        for n,(lo,hi) in bounds.items():
            f = engine(n)(i)
            arr[lo:hi] = np.fromiter((ids.setdefault(f(Ns[j]),len(ids)) for j in range(lo,hi)),
                                     np.int32,hi-lo)
        sigs = list(ids)
        @lru_cache(48)
        def rejects(j):
            d = opposite(sigs[j])
            bad = np.fromiter((not (s&d) for s in sigs),bool,len(sigs))
            return pack(bad[arr])
        columns[i] = arr,rejects
    return columns[i]

@lru_cache(4096)
def single(i,j):
    return engine(int(ns[j]))(i)(Ns[j])

class Budget(Exception):
    pass

def first_bad(K,left,Y):
    if monotonic()-start>252:
        raise Budget
    if not K:
        return (left&-left).bit_length()-1,int(Y[0])
    i = K[0]
    if i not in columns and len(Y)<=16 and left.bit_count()*len(Y)<=48:
        while left:
            bit = left&-left
            left ^= bit
            x = bit.bit_length()-1
            for yy in Y:
                y = int(yy)
                if not any(single(j,x)&opposite(single(j,y)) for j in K):
                    return x,y
        return None
    ids,rejects = column(i)
    vals = ids[Y]
    order = np.argsort(vals,kind='stable')
    vals = vals[order]
    for ys in np.split(Y[order],np.flatnonzero(vals[1:]!=vals[:-1])+1):
        rem = left & rejects(int(ids[ys[0]]))
        if rem:
            hit = first_bad(K[1:],rem,ys)
            if hit is not None:
                return hit
    return None

groups = []
totals = Counter()
for a,b in ((9,11),(10,10),(10,11),(11,11)):
    ordered = diagonal = 0
    for ch in sorted(set(cc)):
        X = pack((ns==a)&((cs&ch)==0))
        Y = np.flatnonzero((ns==b)&(cs==ch)).astype(np.int32)
        if X and len(Y):
            groups.append(((a,b),X,Y))
            ordered += X.bit_count()*len(Y)
            if a==b and ch==0:
                diagonal = len(Y)
    totals[a,b] = ordered if a!=b else (ordered+diagonal)//2
groups.sort(key=lambda t:(t[0],-len(t[2])))

def recover(j):
    n = int(ns[j])
    ix = j-bounds[n][0]
    return next(f for k,f in enumerate(faces(n)) if k==ix)

def independent(pair):
    import networkx as nx
    from pysat.solvers import Solver
    x,y = pair
    na,nb = int(ns[x]),int(ns[y])
    F,G = recover(x),recover(y)
    faces = F+tuple(tuple(v if v<4 else v+na-4 for v in f) for f in G)
    n = na+nb-4
    N = adj(faces,n)
    mult = Counter(e for f in faces for e in combinations(sorted(f),2))
    graph = nx.Graph(list(mult))
    rim = nx.Graph([e for e,d in mult.items() if d==1])
    assert set(mult.values())=={1,2} and n-len(mult)+len(faces)==1
    assert nx.check_planarity(graph)[0] and nx.is_biconnected(graph)
    assert nx.is_connected(rim) and all(d==2 for _,d in rim.degree())
    X = lambda v,k:1+4*v+k
    with Solver(name='g3') as sol:
        for v in range(n):
            sol.add_clause([X(v,k) for k in range(4)])
            for j,k in combinations(range(4),2):
                sol.add_clause([-X(v,j),-X(v,k)])
            for T in combinations(range(4),min(3,N[v].bit_count())-1):
                sol.add_clause([X(u,k) for u in range(n) if N[v]&(1<<u)
                                for k in range(4) if k not in T])
        if not sol.solve():
            return dict(unrestricted_valid_colorings=0,bounded_faces=faces)
        model = set(sol.get_model())
        c = [next(k for k in range(4) if X(v,k) in model) for v in range(n)]
        seen = [len({c[u] for u in range(n) if N[v]&(1<<u)}) for v in range(n)]
        assert all(t>=min(3,d.bit_count()) for t,d in zip(seen,N))
        return dict(sides=(F,G),coloring=''.join(map(str,c)),neighbor_color_counts=seen,deficit=0)

allwords = tuple(range(len(words)))
finished = []
try:
    for size in totals:
        for ab,X,Y in groups:
            if ab==size:
                bad = first_bad(allwords,X,Y)
                if bad is not None:
                    print("EMPTY JOIN",bad,independent(bad),flush=True)
                    raise SystemExit
        finished.append(size)
        print("complete",size,"eligible unordered aligned pairs",totals[size],
              "secs",round(monotonic()-start,1),flush=True)

    # Every encountered support is necessary to hit. Thus when a smallest
    # hitting set of the encountered supports passes, global optimality follows.
    constraints = {}
    while True:
        K = next(K for r in range(16) for K in combinations(allwords,r)
                 if all(any(j in T for j in K) for T in constraints))
        for _,X,Y in groups:
            bad = first_bad(K,X,Y)
            if bad is not None:
                break
        else:
            print(dict(minimum_menu=names(K),size=len(K),all_pairs=sum(totals.values()),
                       lower_bound_supports=[names(T) for T in constraints
                                             if not any(set(S)<set(T) for S in constraints)]),
                  flush=True)
            tight = min(constraints,key=len)
            print("example exact support",names(tight),independent(constraints[tight]),flush=True)
            break
        x,y = bad
        T = tuple(j for j in allwords if single(j,x)&opposite(single(j,y)))
        assert T and T not in constraints and not set(T)&set(K)
        constraints[T] = bad
except Budget:
    print("budget; completed size pairs",finished,"columns",len(columns),flush=True)
```
