```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

R = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)
X, Y = range(13,18), range(18,23)
full = (1<<23)-1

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
        f = c = s&-s
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u&s&~c
            c |= f
        yield c
        s ^= c

def paths(A):
    h = [0]*6
    def dfs(i,d,av):
        h[d] += 1
        if d<5:
            for j in bits(A[i]&av):
                dfs(j,d+1,av&~A[i])
    for i in range(len(A)):
        dfs(i,0,((1<<len(A))-1)^(1<<i))
    return (h[0],*(v//2 for v in h[1:]))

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
            for c in comp(self.U,s):
                if c not in self.cache:
                    T = self.trap(c,2)
                    assert not T.any() or T.all()  # F is connected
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

def summary(H):
    return [(sum(x.bit_count() for x in t),sum(map(bool,t)),t[12]) for t in H]

def scaffold():
    A = list(R)+[0]*11
    for i,x in enumerate(X):
        edge(A,x,12)
        for j in bits(85):
            edge(A,x,j)
        edge(A,x,18+i)
    return A

# Use hulls of actual completions rather than simply postulating edge
# bounds. Every undecided bit then has both values supported by examples.
# Thin has X a clique and X--Y a matching. Thick has X independent and
# X--Y complete. Both have maximum degree ten.
thin = scaffold()
for i,j in combinations(X,2):
    edge(thin,i,j)
print("thin paths and Delta",paths(thin),max(a.bit_count() for a in thin),flush=True)

def hull(box):
    F,U = list(box[0]),list(box[0])
    for A in box[1:]:
        for i in range(23):
            F[i] &= A[i]
            U[i] |= A[i]
    return F,U

def thick(yy,vrow):
    A = scaffold()
    for x in X:
        for y in Y:
            edge(A,x,y)
    for i,j in yy:
        edge(A,18+i,18+j)
    for j in bits(vrow):
        edge(A,12,18+j)
    return A

first = {}
stats = Counter()
atlas = [g for g in nx.graph_atlas_g() if len(g)==5]
for gi,g in enumerate(atlas):
    yy = tuple(g.edges())
    gm = nx.algorithms.isomorphism.GraphMatcher(g,g)
    autos = list(gm.isomorphisms_iter())
    seen = set()
    for vrow in range(32):
        if vrow in seen:
            continue
        orb = {sum(1<<p[j] for j in bits(vrow)) for p in autos}
        seen.update(orb)
        A = thick(yy,vrow)
        h = paths(A)
        if h[-1]:
            stats["P6 in thick"] += len(orb)
            continue
        assert max(a.bit_count() for a in A)==10
        F,U = hull([thin,A])
        assert len(list(comp(F,full)))==1
        H = Game(F,U).guards()
        k = kind(H)
        stats[k] += len(orb)
        if k not in first:
            first[k] = (yy,vrow,F,U,H)
            print("first matching/clique hull",k,gi,yy,vrow,"guard trace",summary(H),
                  "thick P1..P6",h,flush=True)
print("matching/clique hull outcomes (34 unlabeled Y graphs, labeled v-rows)",stats,flush=True)

# Also audit the two-Petersen interval using only P6-free supports.
# If its resulting hull is still strict, P6 propagation of individual
# edge decisions cannot account for the difference between the tests.
P = list(combinations(range(5),2))
F = [0]*23
for off,g in ((0,20),(10,21)):
    for i,j in combinations(range(10),2):
        if set(P[i]).isdisjoint(P[j]):
            edge(F,off+i,off+j)
    for i in bits(1|(F[off]>>off)):
        edge(F,g,off+i)
edge(F,20,21)
edge(F,20,22)
opt = [(i,g) for off,g in ((0,20),(10,21)) for i in range(off,off+10) if not F[g]>>i&1]

def has6(A):
    def dfs(i,d,av):
        nxt = A[i]&av
        if d==5:
            return bool(nxt)
        av &= ~A[i]
        return any(dfs(j,d+1,av) for j in bits(nxt))
    return any(dfs(i,1,full^(1<<i)) for i in range(23))

support = []
for m in range(1<<len(opt)):
    A = F.copy()
    for j in bits(m):
        edge(A,*opt[j])
    if not has6(A):
        support.append((m,A))
for delta in (11,12,None):
    selected = [(m,A) for m,A in support if delta is None or max(a.bit_count() for a in A)==delta]
    L,V = hull([A for m,A in selected])
    H = Game(L,V).guards()
    freq = [sum(m>>j&1 for m,_ in selected) for j in range(len(opt))]
    print("two Petersen: Delta",delta,"P6-free supports",len(selected),"marginal frequencies",freq,
          "fixed-point outcome",kind(H),summary(H),flush=True)
```
