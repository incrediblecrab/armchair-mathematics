```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np

R = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)
X = tuple(range(13,18))
Y = tuple(range(18,23))
D = (12,)+Y
full = (1<<23)-1

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def edge(A,i,j):
    A[i] |= 1<<j
    A[j] |= 1<<i

def nonedge(A,i,j):
    A[i] &= ~(1<<j)
    A[j] &= ~(1<<i)

def comps(A,s):
    while s:
        f = c = s & -s
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u & s & ~c
            c |= f
        yield c
        s ^= c

def paths(A):
    h = [0]*6
    def dfs(i,d,av):
        h[d] += 1
        if d<5:
            for j in bits(av&A[i]):
                dfs(j,d+1,av & ~A[i])
    for i in range(len(A)):
        dfs(i,0,((1<<len(A))-1)^(1<<i))
    return (h[0],*(c//2 for c in h[1:]))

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
                b[m] = b[m&(m-1)] | ((U[j]|1<<j) if j<23 else 0)
            self.tabs.append(np.array(b,dtype=np.uint32))
        self.cache = {}

    def expand(self,T):
        return self.tabs[0][T&255] | self.tabs[1][(T>>8)&255] | self.tabs[2][T>>16]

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
            new = T & E
            if np.array_equal(new,T):
                break
            T = new
        return T

    def park(self,K):
        L = []
        for s in K:
            a = 0
            for c in comps(self.U,s):
                if c not in self.cache:
                    self.cache[c] = bool(self.trap(c,2).any())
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

F = list(R)+[0]*11
for x in X:
    edge(F,12,x)
    for j in bits(85):
        edge(F,x,j)
for i,j in ((18,19),(20,21),(20,22),(21,22),(13,18),(14,20)):
    edge(F,i,j)
U = F.copy()
for i,j in combinations(range(12,23),2):
    edge(U,i,j)

def priv(A):
    return next(((a,b) for a,b in product(range(len(A)),repeat=2) if a!=b
                 and not (A[a]&~(A[b]|1<<b))),None)

def dom3(A):
    N = [a|1<<i for i,a in enumerate(A)]
    return next((p for p in combinations(range(23),3) if N[p[0]]|N[p[1]]|N[p[2]]==full),None)

# A completed graph meeting the minimum-order private-neighbor test.
# Use D as a triangular prism and X as a pentagon.
I = F.copy()
for x in X:
    for y in D:
        edge(I,x,y)
for i in range(5):
    edge(I,X[i],X[(i+1)%5])
for i,j in ((12,18),(12,19),(12,20),(18,21),(19,22)):
    edge(I,i,j)
print("irreducibility control",I,"P1..P6",paths(I),"failing ordered pair",priv(I),
      "Delta",max(a.bit_count() for a in I),"dominating triple",dom3(I))
GI = Game(I,I)
HI = GI.guards()
print("complete irreducibility control nonempty stationary/switch guards",sum(map(bool,HI[0])),
      sum(map(bool,HI[-1])),"unrestricted three-cop states",sum(int(x).bit_count() for x in GI.trap(full,3).flat))

# A no-dominating-triple completion. Keep all subintervals below compatible
# with this graph; they will not be vacuous P6-free branches.
W = F.copy()
for j in (18,19):
    edge(W,13,j)
for j in (20,21,22):
    edge(W,14,j)
print("gamma>=4 control",W,"P1..P6",paths(W),"dominating triple",dom3(W),
      "Delta",max(a.bit_count() for a in W),flush=True)

# Forbid one X-Y edge in each row. Group choices under the symmetries
# of the forced graph fixing 12, 13, 14 and allowing permutations of
# 15,16,17 as well as 21,22. No pruning by a conjectured game outcome.
opts = [tuple(y for y in Y if not W[x] & (1<<y)) for x in X]
seen = set()
out = Counter()
first = None
def kind(H):
    return "stationary" if not all(H[0]) else "strict switch" if not all(H[-1]) else "open"

for a,b in product(*opts[:2]):
    for suffix in combinations_with_replacement(Y,3):
        m = (a,b,*suffix)
        if m in seen:
            continue
        swap = {21:22,22:21}
        t = tuple(swap.get(y,y) for y in m)
        twins = {m,t[:2]+tuple(sorted(t[2:]))}
        seen.update(twins)
        V = U.copy()
        for x,y in zip(X,m):
            nonedge(V,x,y)
        assert not any(w & ~v for w,v in zip(W,V))
        assert dom3(V) is None
        g = Game(F,V)
        H = g.guards()
        k = kind(H)
        out[k] += len(twins)
        if first is None and k=="strict switch":
            first = (m,V,H)
print("gamma>=4 refinements: counts with 15,16,17 sorted",out,"total",len(seen),flush=True)

if first:
    m,V,H = first
    print("first strict gamma>=4 branch, excluded Y per X",m,"optional edges",
          sum((a^b).bit_count() for a,b in zip(F,V))//2,
          "guard trace",[(sum(t.bit_count() for t in s),sum(map(bool,s)),s[12]) for s in H],
          "parked K",H[0],flush=True)

    # Propagate sound P6 consequences at the interval, to distinguish a
    # raw branch advantage from one that survives mandatory reasoning.
    # For every x and every possible D-D edge ij, both present with
    # mixed x-incidences give j-i-x-0-1-8 or its reversal on D.
    L,V = F.copy(),V.copy()
    steps = []
    while True:
        old = tuple(L),tuple(V)
        for x in X:
            for i,j in combinations(D,2):
                for u,v in ((i,j),(j,i)):
                    if L[x]>>u&1 and not V[x]>>v&1:
                        nonedge(V,u,v)
                    if L[u]>>v&1 and L[x]>>u&1:
                        edge(L,x,v)
                    if L[u]>>v&1 and not V[x]>>u&1:
                        nonedge(V,x,v)
        assert not any((l&~w)|(w&~v) for l,w,v in zip(L,W,V))
        if (tuple(L),tuple(V))==old:
            break
        HH = Game(L,V).guards()
        steps.append((sum((a^b).bit_count() for a,b in zip(L,V))//2,
                      kind(HH),sum(map(bool,HH[0]))))
    print("after iterated P6-uniformity propagation, (optional edges,result,nonempty parked sets)",steps)

# Verify the simple one-switch strategy against every legal first-robbber
# placement in the original widest box. R can never move directly to D.
N = [a|1<<i for i,a in enumerate(F)]
initial = full & ~(N[0]|N[6]|N[12])
post = full & ~(N[0]|N[6]|N[13])
onR = [(r,(U[r]|1<<r)&post) for r in bits(initial&4095)]
onY = list(bits(initial&~4095))
assert not any(m for _,m in onR)
assert set(onY)<=set(Y)
assert all((N[18]|N[20])>>y&1 for y in Y)
assert all(N[12]>>x&1 for x in X)
print("one-switch universal initial placement (0,6,12): R starts and safe replies after 12->13",
      onR,"other starts confined to Y with 12 parked",onY)
```
