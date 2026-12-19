```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import random, time, base64, zlib
import numpy as np

R = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)
X = tuple(range(13,18))
Y = tuple(range(18,23))
D = (12,)+Y
full = (1<<23)-1
ym = sum(1<<j for j in Y)
dm = ym|(1<<12)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def edge(A,i,j):
    A[i] |= 1<<j
    A[j] |= 1<<i

def comp(A,s):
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

def paths(A,first=False):
    h = [0]*6
    def dfs(i,d,av):
        h[d] += 1
        if d==5:
            return True
        child = av & ~A[i]
        for j in bits(av&A[i]):
            if dfs(j,d+1,child) and first:
                return True
        return False
    for i in range(len(A)):
        if dfs(i,0,full^(1<<i)) and first:
            return True
    return False if first else (h[0],*(w//2 for w in h[1:]))

class Game:
    def __init__(self,F,U):
        self.U = U
        self.f = [a|1<<i for i,a in enumerate(F)]
        self.nb = [list(bits(a)) for a in self.f]
        w = max(map(len,self.nb))
        self.ix = np.array([a+[a[0]]*(w-len(a)) for a in self.nb])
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

    def parked(self,s):
        kept = 0
        for c in comp(self.U,s):
            if c not in self.cache:
                T = self.trap(c,2)
                assert not T.any() or T.all()
                self.cache[c] = bool(T.any())
            if self.cache[c]:
                kept |= c
        return kept

    def solve(self):
        K = [self.parked(full^a) for a in self.f]
        history = [tuple(K)]
        while any(K):
            P = list(map(int,self.expand(np.array(K,dtype=np.uint32))))
            S = K.copy()
            for v,ne in enumerate(self.nb):
                for w in ne:
                    S[v] &= P[w]
            L = [self.parked(s) for s in S]
            if L==K:
                break
            history.extend((tuple(S),tuple(L)))
            K = L
        return history

def dom3(A):
    N = [a|1<<i for i,a in enumerate(A)]
    return next((p for p in combinations(range(23),3) if N[p[0]]|N[p[1]]|N[p[2]]==full),None)

base = list(R)+[0]*11
for x in X:
    edge(base,x,12)
    for i in bits(85):
        edge(base,x,i)

# Both supports have the same maximum-degree anchor 0, its entire
# neighborhood fixed. A forced matching makes every edge hull connected.
rng = random.Random(19030133818)
xx = list(combinations(range(5),2))
def generate(density):
    # Rows are constant on each Y-component, as forced by y'-y-x-0-1-8.
    A = base.copy()
    p = list(range(5))
    rng.shuffle(p)
    parts = [[p[0]]]
    for j in p[1:]:
        if rng.random()<0.68:
            parts.append([])
        parts[-1].append(j)
    for c in parts:
        for i,j in zip(c,c[1:]):
            edge(A,Y[i],Y[j])
        for i,j in combinations(c,2):
            if rng.randrange(3)==0:
                edge(A,Y[i],Y[j])
        vhit = rng.random()<0.19
        if vhit:
            edge(A,12,Y[rng.choice(c)])
        for i,x in enumerate(X):
            if vhit or i in c or rng.random()<density:
                for j in c:
                    edge(A,x,Y[j])
    p = xx.copy()
    rng.shuffle(p)
    for i,j in p:
        x,y = X[i],X[j]
        if max(A[x].bit_count(),A[y].bit_count())<10 and rng.randrange(3):
            edge(A,x,y)
    assert max(a.bit_count() for a in A)==10
    return tuple(A)

pool = {False:[],True:[]}
seen = set()
attempts = 0
while len(seen)<780 and attempts<12000:
    attempts += 1
    A = generate(rng.choice((0.,.05,.17,.27,.54,.75)))
    if A in seen or paths(A,True):
        continue
    seen.add(A)
    pool[dom3(A) is None].append(A)
print("distinct exact P6-free Delta=10 supports by gamma>=4",
      [(k,len(v)) for k,v in pool.items()],"generated",attempts,flush=True)

# Search for a separation witnessed by a hull of two real, P6-free,
# Delta=10, c=3 graphs, preferably BOTH without a dominating triple.
# Safe prefilters: if D loses to two roaming cops, guard 0 wins;
# if Y wins for the robber, skip that box rather than count it as excluded.
hist = Counter()
best = {}
start = time.monotonic()
for it in range(16000):
    if time.monotonic()-start>215:
        break
    strong = it%4!=3
    if strong and len(pool[True])<2:
        continue
    A = rng.choice(pool[True] if pool[True] else pool[False])
    B = rng.choice(pool[strong] or pool[not strong])
    if A==B:
        continue
    F = tuple(a&b for a,b in zip(A,B))
    U = tuple(a|b for a,b in zip(A,B))
    # No pair of forced closed neighborhoods may dominate D.
    ns = [a|1<<i for i,a in enumerate(F)]
    if any(not (dm&~(a|b)) for i,a in enumerate(ns) for b in ns[i:]):
        hist[strong,"stationary: D dominated"] += 1
        continue
    g = Game(F,U)
    if not g.parked(dm):
        hist[strong,"stationary: D capturable"] += 1
        continue
    if g.parked(ym):
        hist[strong,"Y prefilter: not explored"] += 1
        continue
    H = g.solve()
    k = "stationary" if not all(H[0]) else "strict" if not all(H[-1]) else "open"
    hist[strong,k] += 1
    if k=="strict" and strong not in best:
        best[strong] = A,B
        print("strict hull, both gamma>=4?",strong,"two support adjacency lists",A,B,
              "individual path counts",paths(A),paths(B),"dominating triples",dom3(A),dom3(B),
              "F,U",F,U,"trace (states,live guards,K12)",
              [(sum(s.bit_count() for s in layer),sum(map(bool,layer)),layer[12]) for layer in H],
              "unrestricted relaxed placement witnesses",int(np.count_nonzero(g.trap(full,3))),flush=True)
        for C in (A,B):
            game = Game(C,C)
            for j in (2,3):
                T = game.trap(full,j)
                ps = list(combinations_with_replacement(range(23),j))
                masks = [int(T[p]) for p in ps]
                print("support unrestricted",j,"coverage/states",sum(map(bool,masks)),sum(a.bit_count() for a in masks))
                if j==3 and all(masks):
                    print("candidate",C,paths(C),base64.b64encode(zlib.compress(np.array(masks,dtype='<u4').tobytes())).decode())
    if k=="open":
        T = g.trap(full,3)
        hist[strong,"open, unrestricted relaxation nonempty" if T.any() else "open, unrestricted relaxation empty"] += 1
    if True in best:
        break
print("support-tight R-branch search",sorted(hist.items()),flush=True)
```
