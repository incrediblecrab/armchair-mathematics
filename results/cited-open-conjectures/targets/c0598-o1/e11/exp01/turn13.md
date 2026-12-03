```python
from itertools import combinations, permutations, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter, defaultdict
from time import monotonic
import numpy as np

M = [0,1,1,1,1,18,20,24,104,164,194,104,164,194,120,18833,9249,4673,46616,32888]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def mask(xs):
    return sum(1<<j for j in xs)
def union(xs):
    return reduce(or_,xs,0)
def lift(T,s):
    return mask(T[i] for i in bits(s))

# Test ALL moves from the four marked starts, permitting arbitrary graph
# order. Represent every possible exterior vertex by its full seed type.
# Seed vertices themselves can be represented by their true-twin types:
# cloning a vertex cannot create an induced P6. Thus a repeated selection
# or a pass does not require the witness vertices to be distinct.
A = M.copy()
for i,s in enumerate(M):
    for j in bits(s):
        A[j] |= 1<<i
n = len(A)
N = [s|1<<j for j,s in enumerate(A)]
I = {k:list(combinations(range(k),2)) for k in (4,5)}
bad5 = defaultdict(set)
bad4 = defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    E = {tuple(sorted(t)) for t in zip(p,p[1:])}
    def shape(k):
        return mask(j for j,t in enumerate(I[k]) if t in E)
    def sub(v,k):
        return mask(j for j in range(k) if (j,v) in E)
    bad5[shape(5)].add(sub(5,5))
    if (4,5) in E:
        bad4[shape(4)][sub(4,4)].add(sub(5,4))
def pat(T):
    return mask(j for j,(a,b) in enumerate(I[len(T)]) if A[T[a]]>>T[b]&1)

# Incremental exact enumeration of all one-vertex attachments. A P6 using
# the added vertex is first recognized at its highest-numbered seed vertex.
arr = np.array([s for s in range(16) if s],dtype=np.int32)
for i in range(4,n):
    arr = np.concatenate((arr,arr|(1<<i)))
    for t in combinations(range(i),4):
        T = t+(i,)
        bad = bad5.get(pat(T))
        if bad:
            m = mask(T)
            for s in bad:
                arr = arr[(arr&m)!=lift(T,s)]
P = list(map(int,sorted(arr)))
K = len(P)
print("20-vertex seed, admissible full types:",K,flush=True)
assert set(N)<=set(P)
V = (1<<K)-1
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')
arr = np.array(P,dtype=np.int32)
B = [pack((arr&(1<<i))!=0) for i in range(n)]
neighbors = [list(bits(s)) for s in N]

# Each rule is a rectangle Q x W of forbidden adjacent type pairs,
# witnessed by an actual six-vertex path. Merge equal left sides.
rects = {}
for T in combinations(range(n),4):
    rel = bad4.get(pat(T))
    if rel:
        m = mask(T)
        classes = {}
        def cls(s):
            if s not in classes:
                classes[s] = pack((arr&m)==lift(T,s))
            return classes[s]
        for s,bs in rel.items():
            left = cls(s)
            right = union(cls(t) for t in bs)
            if left and right:
                rects[left] = rects.get(left,0)|right
print("distinct nonempty forbidden rectangles, exact type-pair table MiB:",
      len(rects),round(K*K/8/2**20,2),flush=True)

# Transpose by machine-sized blocks. A row is the full legal successor
# type set for a robber at q. Arbitrary attachments to the seed are
# allowed; ignoring conflicts among three or more exterior vertices
# overestimates evasion and so is safe for proving a branch impossible.
def make_rows():
    W = (K+63)//64
    F = np.full((K,W),np.uint64((1<<64)-1),dtype=np.uint64)
    F[:,-1] = np.uint64((1<<((K-1)%64+1))-1)
    for left,right in rects.items():
        idx = np.frombuffer(np.unpackbits(
            np.frombuffer(left.to_bytes((K+7)//8,'little'),dtype=np.uint8),
            bitorder='little')[:K],dtype=np.uint8).nonzero()[0]
        rightw = np.frombuffer(right.to_bytes(8*W,'little'),dtype='<u8')
        for z in range(0,len(idx),128):
            F[idx[z:z+128]] &= ~rightw
    return [int.from_bytes(f.tobytes(),'little') for f in F]
if K<=24000:
    F = make_rows()
    assert all(f>>j&1 for j,f in enumerate(F))
    assert all(F[P.index(N[i])]&B[i]==B[i] for i in range(n))
    # Aggregate OR over a dense type subset by stopping once all active
    # targets have already been reached. Cache exact dilations ONLY.
    @lru_cache(maxsize=16000)
    def dil(s):
        w = 0
        for j in bits(s):
            w |= F[j]
            if w==V:
                break
        return w
    @lru_cache(None)
    def pair(a,b):
        safe = [V & ~(B[a]|B[b]|B[c]) for c in range(n)]
        x = safe
        while True:
            w = [dil(s) for s in x]
            y = [reduce(and_,(w[j] for j in neighbors[c]),s) for c,s in enumerate(safe)]
            if y==x:
                return x
            x = y
    @lru_cache(None)
    def joint(T):
        a,b,c = T
        return pair(a,b)[c]&pair(a,c)[b]&pair(b,c)[a]
    for i in range(4):
        r = 4+i
        C = tuple(j for j in range(4) if j!=i)
        moves = sorted({tuple(sorted(t)) for t in product(*(neighbors[c] for c in C))})
        counts = [(int((s:=joint(T)&B[r]).bit_count()),T,s) for T in moves]
        h = Counter(z for z,T,s in counts)
        print("omission, root, distinct moves, impossible moves, five scarcest replies"
              " (count,move,first 5 allowed full masks):",i,r,len(moves),h[0],
              [(z,T,[P[j] for _,j in zip(range(5),bits(s))])
               for z,T,s in sorted(counts)[:5]],flush=True)
else:
    # A memory cap is not an exclusion. Compute exact per-move necessary
    # witnesses for one additional mobile turn without a quadratic table.
    ordered = list(rects.items())
    @lru_cache(maxsize=1800)
    def row(q):
        bit = 1<<q
        return V & ~union(w for l,w in ordered if l&bit)
    @lru_cache(None)
    def safe(T):
        return V & ~union(B[t] for t in T)
    end = monotonic()+155
    for i in range(4):
        r = 4+i
        C = tuple(j for j in range(4) if j!=i)
        moves = {tuple(sorted(t)) for t in product(*(neighbors[c] for c in C))}
        completed = 0
        closed = []
        for T in sorted(moves,key=lambda T:(safe(T)&B[r]).bit_count()):
            if monotonic()>end:
                break
            U = {tuple(sorted(T[:k]+(w,)+T[k+1:]))
                 for k in range(3) for w in neighbors[T[k]]}
            demands = sorted((safe(u) for u in U),key=int.bit_count)
            if not any(all(row(q)&d for d in demands) for q in bits(safe(T)&B[r])):
                closed.append(T)
            completed += 1
        print("omission,root,distinct moves,tested,unbounded-order one-mobile-turn contradictions:",
              i,r,len(moves),completed,closed[:15],len(closed),flush=True)
```
