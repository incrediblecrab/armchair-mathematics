```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import base64, random, zlib
import numpy as np

R = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def edge(A,i,j):
    A[i] |= 1 << j
    A[j] |= 1 << i

def components(A,s):
    while s:
        t = s & -s
        frontier = t
        while frontier:
            u = 0
            for i in bits(frontier):
                u |= A[i]
            frontier = u & s & ~t
            t |= frontier
        yield t
        s ^= t

def path_counts(A, existence_only=False):
    n = len(A)
    counts = [0]*6
    def visit(i,d,available):
        counts[d-1] += 1
        if d == 6:
            return True
        child_available = available & ~A[i]
        for j in bits(available & A[i]):
            if visit(j,d+1,child_available) and existence_only:
                return True
        return False
    for i in range(n):
        if visit(i,1,((1<<n)-1) ^ (1<<i)) and existence_only:
            return True
    return False if existence_only else (counts[0],*(x//2 for x in counts[1:]))

class Game:
    # F: forced cop edges and capture; U: possible robber edges.
    def __init__(self,F,U):
        self.F,self.U = tuple(F),tuple(U)
        n = self.n = len(F)
        self.full = (1<<n)-1
        assert n <= 32 and len(U)==n
        for i in range(n):
            assert not (F[i] & ~U[i] or U[i] & (1<<i))
            for j in range(n):
                assert ((F[i]>>j)^(F[j]>>i))&1 == 0
                assert ((U[i]>>j)^(U[j]>>i))&1 == 0
        self.f = [F[i]|(1<<i) for i in range(n)]
        self.u = [U[i]|(1<<i) for i in range(n)]
        lists = [list(bits(s)) for s in self.f]
        width = max(map(len,lists))
        self.ix = np.array([a+[a[0]]*(width-len(a)) for a in lists])
        self.tabs = []
        for offset in range(0,n,8):
            tab = [0]*256
            for m in range(1,256):
                j = offset+(m & -m).bit_length()-1
                tab[m] = tab[m & (m-1)] | (self.u[j] if j<n else 0)
            self.tabs.append(np.array(tab,dtype=np.uint32))
        self.cache = {}

    def expand(self,T):
        out = self.tabs[0][T & 255]
        for b,tab in enumerate(self.tabs[1:],1):
            out |= tab[(T >> (8*b)) & 255]
        return out

    def trap(self,s,h):
        # T[placement] is the mask of surviving cops-to-move robber states.
        T = np.full((self.n,)*h,s,dtype=np.uint32)
        safe = np.array([self.full ^ f for f in self.f],dtype=np.uint32)
        for ax in range(h):
            shape = [1]*h
            shape[ax] = self.n
            T &= safe.reshape(shape)
        while T.any():
            E = self.expand(T)
            for ax in range(h):
                E = np.bitwise_and.reduce(np.take(E,self.ix,axis=ax),axis=ax+1)
            new = T & E
            if np.array_equal(new,T):
                break
            T = new
        return T

    def stationary(self,K):
        out = []
        for s in K:
            kept = 0
            for c in components(self.U,s):
                if c not in self.cache:
                    self.cache[c] = bool(self.trap(c,2).any())
                if self.cache[c]:
                    kept |= c
            out.append(kept)
        return out

    def guards(self):
        K = [self.full ^ f for f in self.f]
        K = self.stationary(K)
        start = tuple(K)
        def summary(k):
            return sum(x.bit_count() for x in k), sum(bool(x) for x in k), k[12].bit_count()
        trace = [('park',summary(K))]
        while any(K):
            pre = list(map(int,self.expand(np.array(K,dtype=np.uint32))))
            switched = K.copy()
            for v in range(self.n):
                for w in bits(self.f[v]):
                    switched[v] &= pre[w]
            reduced = self.stationary(switched)
            if reduced == K:
                break
            trace.append(('switch',summary(switched)))
            if switched != reduced:
                trace.append(('park',summary(reduced)))
            K = reduced
        return start,tuple(K),trace

def control(extra):
    # The last `extra` Y vertices are outside N[12], separate from R there.
    A = list(R)+[0]*11
    for i in range(13,23-extra):
        edge(A,12,i)
    for x in range(13,18):
        for y in range(18,23):
            edge(A,x,y)
        for r in (0,2,4,6):
            edge(A,x,r)
    return A

def exact_completion(A):
    game = Game(A,A)
    initial,final,trace = game.guards()
    counts = path_counts(A)
    T = game.trap(game.full,3)
    placements = list(combinations_with_replacement(range(len(A)),3))
    masks = [int(T[p]) for p in placements]
    print("complete: induced P1..P6",counts,
          "guard trace (states,nonempty guards,states at 12)",trace,
          "unrestricted (covered placements,total placements,states)",
          (sum(map(bool,masks)),len(masks),sum(x.bit_count() for x in masks)),flush=True)
    if counts[-1]==0 and all(masks):
        print("candidate adjacency",A,"closed evasion masks, lexicographic triples, zlib/base64 <u4:",
              base64.b64encode(zlib.compress(np.array(masks,dtype='<u4').tobytes())).decode())
    return game

for extra in (0,1,2):
    A = control(extra)
    print("extra exterior vertices",extra,flush=True)
    g = exact_completion(A)
    parked = g.trap((1<<12)-1,2)
    pairs = list(combinations_with_replacement(range(23),2))
    print("parked at 12, robber confined to R: covered pairs,states",
          sum(bool(parked[p]) for p in pairs),sum(int(parked[p]).bit_count() for p in pairs))

# Recover the possible single-neighbor traces on the supplied 12-vertex residual.
# Viability here means R+x+v is P6-free and two cops still lose on confined R.
single = Counter()
viable = []
for m in range(1,1<<12):
    A = list(R)+[0,0]
    edge(A,12,13)
    for j in bits(m):
        edge(A,13,j)
    if path_counts(A,True):
        continue
    single[m.bit_count(),"P6-free"] += 1
    if Game(A,A).trap((1<<12)-1,2).any():
        single[m.bit_count(),"viable"] += 1
        viable.append(m)
print("12-residual single traces (size,P6-free,viable):",
      [(i,single[i,"P6-free"],single[i,"viable"]) for i in range(1,13)])
print("viable labeled masks:",viable[:100],"total",len(viable),flush=True)

# Look for a strict separation from *every* stationary guard, not just guard 12.
# Each interval has the explicit connected completion U. No P6-freeness
# assumption is used in pruning other completions of the interval.
rng = random.Random(190301338)
first = None
for extra in (0,1,2):
    U = control(extra)
    hist = Counter()
    for density in (25,50,75):
        for rep in range(32):
            F = list(R)+[0]*11
            for i,j in combinations(range(23),2):
                if j<12 or not (U[i]>>j)&1:
                    continue
                if i==12 or rng.randrange(100)<density:
                    edge(F,i,j)
            if len(list(components(F,(1<<23)-1))) != 1:
                hist[density,"forced graph disconnected; skipped"] += 1
                continue
            start,end,trace = Game(F,U).guards()
            kind = ("stationary suffices" if not all(start) else
                    "switch strictly excludes" if not all(end) else "relaxation survives")
            hist[density,kind] += 1
            if kind=="switch strictly excludes" and first is None:
                first = extra,F,trace
    print("partial intervals: extra",extra,sorted(hist.items()),flush=True)
print("first strict partial certificate (extra,forced adjacency,trace); possible adjacency=control(extra):",first)
```
