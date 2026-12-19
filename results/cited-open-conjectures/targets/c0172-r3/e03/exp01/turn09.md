```python
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import numpy as np

# Five-vertex joins of guarded disks, including arbitrary-depth inflations.
# Base: any 8-vertex disk. Independently guard any >=3 bounded faces.
# Each side has >=11 vertices, so every glued graph has order >=17.
start = monotonic()

def gen(m,t):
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
                yield ((0,m-1,m),)+a

@lru_cache(None)
def small(m,t):
    return tuple(gen(m,t))

def disks(m,t):
    return small(m,t) if m+t<=9 else gen(m,t)

def adj(F,n):
    N = [0]*n
    for f in F:
        z = sum(1<<v for v in f)
        for v in f:
            N[v] |= z^(1<<v)
    return N

def pack(x):
    return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')

pc = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
def private_masks(k):
    I = np.arange(4**k,dtype=np.uint32)
    M = np.zeros((1<<k,len(I)),dtype=np.uint8)
    for s in range(1,1<<k):
        b = s&-s
        M[s] = M[s^b] | np.left_shift(np.uint8(1),((I>>(2*(b.bit_length()-1)))&3).astype(np.uint8))
    return M

def known(w):
    g = [0]*(1<<len(w))
    for s in range(1,len(g)):
        b = s&-s
        g[s] = g[s^b] | (1<<w[b.bit_length()-1])
    return g

# A permissible terminal inflation of a guard must admit a fully satisfied
# coloring with its attachment triangle rainbow. Check this criterion
# directly, including the three boundary vertices, for EVERY triangular
# disk through order 11. A failing pinned test is not a counterexample.
def terminals(n):
    M = private_masks(n-3)
    g = known((0,1,2))
    U = (1<<M.shape[1])-1
    ok = [pack(pc[M[s>>3]|g[s&7]]>=min(3,s.bit_count())) for s in range(1<<n)]
    passed = failed = 0
    first = None
    for F in disks(3,n-3):
        S = U
        for s in sorted(adj(F,n),key=int.bit_count):
            S &= ok[s]
            if not S:
                break
        if S:
            passed += 1
        else:
            failed += 1
            if first is None:
                first = F
    return passed,failed,first

for n in range(4,12):
    a,b,f = terminals(n)
    print("terminal inflation test",n,"passed",a,"failed",b,"first failure",f,flush=True)

H = (1,5,25,125,625)
unit = (1<<3125)-1
ideal = [0]*3125
for row in product(range(5),repeat=5):
    down = [range(5) if t==4 else (0,t) if t else (0,) for t in row]
    ideal[sum(a*b for a,b in zip(row,H))] = sum(
        1<<sum(a*b for a,b in zip(s,H)) for s in product(*down))
slices = [sum(1<<j for j in range(3125) if (j//h)%5==0) for h in H]
@lru_cache(4096)
def opposite(s):
    for h,mask in zip(H,slices):
        u,a,b,c,z = [(s>>(j*h))&mask for j in range(5)]
        s = z | ((b|c|z)<<h) | ((a|c|z)<<(2*h)) | ((a|b|z)<<(3*h)) | ((u|a|b|c|z)<<(4*h))
    return s

chords = [(i,j) for i,j in combinations(range(5),2) if j>i+1]
bases,starts,cc = [],[],bytearray()
for m in range(5,9):
    for F in disks(m,8-m):
        N = adj(F,8)
        fs = [sum(1<<v for v in f) for f in F]
        c = sum(1<<j for j,(u,v) in enumerate(chords) if N[u]&(1<<v))
        covered = [0]*(1<<len(F))
        for s in range(1,len(covered)):
            b = s&-s
            covered[s] = covered[s^b] | fs[b.bit_length()-1]
        choices = tuple((s,cv) for s,cv in enumerate(covered) if s.bit_count()>=3)
        starts.append(len(cc))
        bases.append((F,N,fs,choices))
        cc.extend(bytes([c])*len(choices))
cs = np.frombuffer(cc,dtype=np.uint8)
print("marked cores",len(bases),"guarded sides",len(cs),"secs",round(monotonic()-start,1),flush=True)

words = [w for w in product(range(4),repeat=5) if w[0]==0 and
         all(w[i]<=1+max(w[:i]) for i in range(1,5))]
words.sort(key=lambda w:(sum(w[i]==w[i+1] for i in range(4)),
                         sum(w[i]==w[i+2] for i in range(3)),-len(set(w)),w))
M = private_masks(3)
U = (1<<64)-1

@lru_cache(None)
def tables(i):
    w = words[i]
    g = known(w)
    mask = [M[s>>5]|g[s&31] for s in range(256)]
    rain = [pack(pc[z]==3) for z in mask]
    ok = [pack(pc[z]>=min(3,s.bit_count())) for s,z in enumerate(mask)]
    axes = []
    for h in (1,0,1,2,3):
        a = 1<<w[h]
        ax = []
        for z in mask:
            top = pack(pc[z]>=3)
            bot = pack(z==a)
            mid = [pack(z==(a|1<<j)) for j in range(4) if j!=w[h]]
            ax.append((top,bot,*mid))
        axes.append(ax)
    return rain,ok,axes

def projector(N,axes):
    A = [a[s] for a,s in zip(axes,N[:5])]
    def project(S,covered):
        if not S:
            return 0
        alltop = S
        for i in range(5):
            if not covered&(1<<i):
                alltop &= A[i][0]
        if alltop:
            return unit
        out = 0
        while S:
            W = D = S
            row = 0
            for i,(h,(top,bot,a,b,c)) in enumerate(zip(H,A)):
                if covered&(1<<i):
                    row += 4*h
                elif (v:=W&top):
                    W = v
                    row += 4*h
                elif (v:=W&a):
                    W = v
                    D &= bot|a
                    row += h
                elif (v:=W&b):
                    W = v
                    D &= bot|b
                    row += 2*h
                elif (v:=W&c):
                    W = v
                    D &= bot|c
                    row += 3*h
                else:
                    D &= bot
            assert D
            S ^= D
            out |= ideal[row]
        return out
    return project

# In every guarded face the three old vertices must be rainbow. Choosing
# its missing fourth color for the guard jointly maximizes every corner's
# capped satisfaction: all three then see >=3. No properness elsewhere.
def profiles(core,i):
    F,N,fs,choices = core
    rain,ok,axes = tables(i)
    p = projector(N,axes)
    faceok = [rain[s] for s in fs]
    allowed = [U]*(1<<len(F))
    for s in range(1,len(allowed)):
        b = s&-s
        allowed[s] = allowed[s^b] & faceok[b.bit_length()-1]
    off = [U]*8
    for t in range(8):
        for j in range(3):
            if not t&(1<<j):
                off[t] &= ok[N[5+j]]
    memo = {}
    for s,cv in choices:
        S = allowed[s]&off[cv>>5]
        if not S:
            yield 0
        else:
            key = S,cv&31
            if key not in memo:
                memo[key] = p(*key)
            yield memo[key]

def where(j):
    k = bisect_right(starts,j)-1
    return k,j-starts[k]

@lru_cache(2048)
def single(i,j):
    k,l = where(j)
    F,N,fs,choices = bases[k]
    s,cv = choices[l]
    rain,ok,axes = tables(i)
    S = U
    for a,z in enumerate(fs):
        if s&(1<<a):
            S &= rain[z]
    for v in range(5,8):
        if not cv&(1<<v):
            S &= ok[N[v]]
    return projector(N,axes)(S,cv&31)

columns = {}
def column(i):
    if i not in columns:
        ids = {}
        arr = np.fromiter((ids.setdefault(s,len(ids)) for core in bases for s in profiles(core,i)),
                          np.int32,len(cs))
        sigs = list(ids)
        @lru_cache(64)
        def rejects(j):
            d = opposite(sigs[j])
            flags = np.fromiter((not(s&d) for s in sigs),bool,len(sigs))
            return pack(flags[arr])
        columns[i] = arr,rejects
    return columns[i]

def rebuild(j):
    k,l = where(j)
    F,_,_,choices = bases[k]
    s = choices[l][0]
    A = []
    n = 8
    for i,f in enumerate(F):
        if s&(1<<i):
            A.extend((u,v,n) for u,v in combinations(f,2))
            n += 1
        else:
            A.append(f)
    return n,tuple(A),F,s

def independent(x,y):
    from pysat.solvers import Solver
    import networkx as nx
    na,F,ca,sa = rebuild(x)
    nb,G,cb,sb = rebuild(y)
    # Reflect B across the path; its labels are already in glued coordinates.
    faces = F+tuple(tuple(v if v<5 else v+na-5 for v in f) for f in G)
    n = na+nb-5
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
        seen = [len({c[u] for u in range(n) if N[v]&(1<<u)}) for u0 in ()] if False else [
            len({c[u] for u in range(n) if N[v]&(1<<u)}) for v in range(n)]
        assert all(t>=min(3,d.bit_count()) for t,d in zip(seen,N))
        return dict(guarded_cores=((ca,sa),(cb,sb)),order=n,coloring=''.join(map(str,c)),
                    neighbor_color_counts=seen,deficit=0)

hist = Counter()
hard = (-1,None,None)
def count(i,n,x,y):
    global hard
    hist[i] += n
    if i>hard[0]:
        hard = i,x,y

def empty(x,y):
    print("EMPTY JOIN",x,y,independent(x,y),flush=True)
    raise SystemExit

def resolve(i,left,Y):
    nl = left.bit_count()
    if i==len(words):
        empty((left&-left).bit_length()-1,int(Y[0]))
    if i not in columns and nl*len(Y)<=48:
        while left:
            bit = left&-left
            left ^= bit
            x = bit.bit_length()-1
            for yy in Y:
                y = int(yy)
                for k in range(i,len(words)):
                    if single(k,x)&opposite(single(k,y)):
                        count(k,1,x,y)
                        break
                else:
                    empty(x,y)
        return
    arr,rejects = column(i)
    vals = arr[Y]
    order = np.argsort(vals,kind='stable')
    vals = vals[order]
    for ys in np.split(Y[order],np.flatnonzero(vals[1:]!=vals[:-1])+1):
        rem = left & rejects(int(arr[ys[0]]))
        if rem!=left:
            z = left^rem
            count(i,(nl-rem.bit_count())*len(ys),(z&-z).bit_length()-1,int(ys[0]))
        if rem:
            resolve(i+1,rem,ys)

ccount = Counter(cc)
expected = sum(a*b for h,a in ccount.items() for j,b in ccount.items() if not h&j)
for ch,ct in ccount.most_common():
    X = pack((cs&ch)==0)
    before = sum(hist.values())
    resolve(0,X,np.flatnonzero(cs==ch).astype(np.int32))
    assert sum(hist.values())-before==ct*X.bit_count()
assert sum(hist.values())==expected
_,x,y = hard
print(dict(eligible_ordered=expected,eligible_unordered=(expected+ccount[0])//2,
           seed_glued_order_range=(17,29),empty_joins=0,columns_used=len(columns),
           hardest_pair_feasible_words=[''.join(map(str,w)) for i,w in enumerate(words)
                                       if single(i,x)&opposite(single(i,y))],
           independent=independent(x,y),secs=round(monotonic()-start,1)),flush=True)
```
