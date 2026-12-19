```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import base64, zlib
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def edge(A,i,j):
    A[i] |= 1<<j
    A[j] |= 1<<i

def components(A,s):
    while s:
        c = t = s & -s
        while t:
            u = 0
            for i in bits(t):
                u |= A[i]
            t = u & s & ~c
            c |= t
        yield c
        s ^= c

def paths(A):
    h = [0]*6
    witness = None
    def dfs(i,p,av):
        nonlocal witness
        h[len(p)-1] += 1
        if len(p)==6:
            if witness is None:
                witness = p
            return
        for j in bits(av&A[i]):
            dfs(j,p+(j,),av & ~A[i])
    for i in range(len(A)):
        dfs(i,(i,),((1<<len(A))-1)^(1<<i))
    return (h[0],*(w//2 for w in h[1:])),witness

full = (1<<23)-1
placements = {k:list(combinations_with_replacement(range(23),k)) for k in (1,2,3)}

class Game:
    def __init__(self,F,U):
        self.U = U
        self.f = [a|1<<i for i,a in enumerate(F)]
        self.nb = [list(bits(a)) for a in self.f]
        width = max(map(len,self.nb))
        self.ix = np.array([a+[a[0]]*(width-len(a)) for a in self.nb])
        self.tabs = []
        for off in (0,8,16):
            b = [0]*256
            for m in range(1,256):
                j = off+(m&-m).bit_length()-1
                b[m] = b[m&(m-1)]|((U[j]|1<<j) if j<23 else 0)
            self.tabs.append(np.array(b,dtype=np.uint32))
        self.cache = {}

    def expand(self,T):
        return self.tabs[0][T&255]|self.tabs[1][(T>>8)&255]|self.tabs[2][T>>16]

    def trap(self,s,h):
        T = np.full((23,)*h,s,dtype=np.uint32)
        safe = np.array([full^a for a in self.f],dtype=np.uint32)
        for ax in range(h):
            shape = [1]*h
            shape[ax] = 23
            T &= safe.reshape(shape)
        while T.any():
            E = self.expand(T)
            for ax in range(h):
                E = np.bitwise_and.reduce(np.take(E,self.ix,axis=ax),axis=ax+1)
            new = T&E
            if np.array_equal(new,T):
                break
            T = new
        return T

    def park(self,K):
        L = []
        for s in K:
            a = 0
            for c in components(self.U,s):
                if c not in self.cache:
                    T = self.trap(c,2)
                    assert not T.any() or T.all()
                    self.cache[c] = bool(T.any())
                if self.cache[c]:
                    a |= c
            L.append(a)
        return L

    def guards(self):
        K = self.park([full^a for a in self.f])
        history = [tuple(K)]
        while any(K):
            P = list(map(int,self.expand(np.array(K,dtype=np.uint32))))
            S = K.copy()
            for v,ne in enumerate(self.nb):
                for w in ne:
                    S[v] &= P[w]
            L = self.park(S)
            if L==K:
                break
            history.extend((tuple(S),tuple(L)))
            K = L
        return history

def kind(H):
    return "stationary" if not all(H[0]) else "strict switch" if not all(H[-1]) else "open"

P = list(combinations(range(5),2))
Pmask = [sum(1<<j for j,t in enumerate(P) if set(t).isdisjoint(s)) for s in P]
base = list(Pmask)+[a<<10 for a in Pmask]+[0]*3
for g,off in ((20,0),(21,10)):
    for i in bits(1|Pmask[0]):
        edge(base,g,off+i)
for i,j in combinations((20,21,22),2):
    edge(base,i,j)
opt = [(off+i,g) for off,g in ((0,20),(10,21)) for i in range(1,7)]
def build(m):
    A = base.copy()
    for e in bits(m):
        edge(A,*opt[e])
    return A

# Exact orbit decomposition, using only automorphisms of the explicitly
# labeled Petersen graph fixing the root subset {0,1}, and swapping sides.
perms = []
for a,b in product(permutations(range(2)),permutations(range(2,5))):
    p = a+b
    perm = [P.index(tuple(sorted((p[i],p[j])))) for i,j in P]
    assert perm[0]==0 and set(perm[1:7])==set(range(1,7))
    perms.append(perm)
os = []
seen = set()
for m in range(64):
    if m not in seen:
        orbit = {sum(1<<(p[i+1]-1) for i in bits(m)) for p in perms}
        seen.update(orbit)
        os.append(sorted(orbit))
assert len(seen)==64

stats = Counter()
support = []
strong = []
most = None
all_masks = set()
for i,oa in enumerate(os):
    for ob in os[i:]:
        a,b = oa[0],ob[0]
        m = a | (b<<6)
        orb = {x | (y<<6) for x in oa for y in ob}|{y | (x<<6) for x in oa for y in ob}
        assert not all_masks.intersection(orb)
        all_masks.update(orb)
        A = build(m)
        counts,w = paths(A)
        game = Game(A,A)
        H = game.guards()
        k = kind(H)
        c = 4
        for num in (1,2,3):
            T = game.trap(full,num)
            if not T.any():
                c = num
                break
            assert T.all()
        stats[bool(w),k,c] += len(orb)
        if c==4 and not w:
            masks = [int(T[p]) for p in placements[3]]
            print("candidate",A,counts,base64.b64encode(zlib.compress(np.array(masks,dtype='<u4').tobytes())).decode())
        if not w:
            support.extend(orb)
            if not any((game.f[x]|game.f[y]|game.f[z])==full for x,y,z in placements[3]):
                strong.extend(orb)
        if k=="strict switch" and (most is None or counts[-1]<most[0]):
            most = (counts[-1],m,c,counts,w,
                    [(sum(s.bit_count() for s in layer),sum(map(bool,layer))) for layer in H])
print("complete triangle box: side orbits, two-side orbit reps, graphs",
      len(os),len(os)*(len(os)+1)//2,len(all_masks))
print("complete graph census (contains induced P6, guard outcome, exact c)",sorted(stats.items()))
print("fewest induced P6 among fully specified strict-switch graphs, mask,c,P1..P6,witness,trace",most)
print("exact P6-free gamma>=4 support masks",sorted(strong),flush=True)

# Identify a small exact set of genuine completions supporting every
# undecided bit of a strictly separating P6-free, fixed-Delta branch.
subset_stats = Counter()
for size in range(1,len(strong)+1):
    for sub in combinations(sorted(strong),size):
        lo,hi = 4095,0
        for m in sub:
            lo &= m
            hi |= m
        F,U = build(lo),build(hi)
        H = Game(F,U).guards()
        subset_stats[size,kind(H)] += 1
        if kind(H)=="strict switch":
            print("strict support set,lo,hi",sub,lo,hi,
                  "post-parking refuges at gates",tuple(H[0][20:22]),
                  "post-switch gates",tuple(H[1][20:22]))
print("all nonempty gamma>=4 support subfamilies",sorted(subset_stats.items()))

# Independent, scalar verification of the full two-roamer relation for
# each stationary guard on the strict box. Compare the direction of
# quantifiers directly against individual unordered simultaneous moves.
F,U = build(0),build(4095)
g = Game(F,U)
K = g.guards()[0]
N = g.f
Uclosed = [a|1<<i for i,a in enumerate(U)]
qs = placements[2]
moves = {p:{tuple(sorted((i,j))) for i in bits(N[p[0]]) for j in bits(N[p[1]])} for p in qs}
def scalar_trap(S):
    T = {p:S&~(N[p[0]]|N[p[1]]) for p in qs}
    while True:
        E = {p:sum(1<<r for r in bits(S) if Uclosed[r]&s) for p,s in T.items()}
        new = T.copy()
        for p in qs:
            for dest in moves[p]:
                new[p] &= E[dest]
        if new==T:
            return new
        T = new

# For each guard choose the opposite Petersen copy; for 22 choose the
# left. There are no cross-copy moves. These are sufficient lower
# certificates, not assumptions about all robber positions.
rel = {}
for S in (1023,1023<<10):
    T = scalar_trap(S)
    G = g.trap(S,2)
    assert all(T[p]==int(G[p]) and T[p] for p in qs)
    checks = [(Uclosed[r]&T[q]).bit_count() for p in qs for r in bits(T[p]) for q in moves[p]]
    assert min(checks)>0
    rel[S] = (len(qs),sum(t.bit_count() for t in T.values()),len(checks),min(checks))
for v in range(23):
    S = 1023<<10 if v<10 or v==20 else 1023
    assert not (S&N[v]) and S&K[v]==S
print("closed stationary evasion certificates for all guards: refuge -> (placements,states,legal move checks,min replies)",rel)
print("exact full relaxed 3-cop placement coverage",
      sum(bool(t) for t in (lambda T:(T[p] for p in placements[3]))(g.trap(full,3))),"of",len(placements[3]))
```
