```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def edge(A,i,j):
    A[i] |= 1<<j
    A[j] |= 1<<i

def comps(A,s):
    while s:
        c = f = s & -s
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u & s & ~c
            c |= f
        yield c
        s ^= c

def paths(A):
    count = [0]*6
    def dfs(i,d,av):
        count[d-1] += 1
        if d<6:
            for j in bits(av&A[i]):
                dfs(j,d+1,av & ~A[i])
    for i in range(len(A)):
        dfs(i,1,((1<<len(A))-1)^(1<<i))
    return (count[0],*(c//2 for c in count[1:]))

def has6(A):
    def dfs(i,d,av):
        nxt = av & A[i]
        if d==5:
            return bool(nxt)
        av &= ~A[i]
        return any(dfs(j,d+1,av) for j in bits(nxt))
    return any(dfs(i,1,((1<<len(A))-1)^(1<<i)) for i in range(len(A)))

class Game:
    def __init__(self,F,U=None):
        U = F if U is None else U
        self.n = n = len(F)
        self.full = (1<<n)-1
        self.U = U
        self.f = [a|1<<i for i,a in enumerate(F)]
        self.u = [a|1<<i for i,a in enumerate(U)]
        self.nb = [list(bits(a)) for a in self.f]
        width = max(map(len,self.nb))
        self.ix = np.array([a+[a[0]]*(width-len(a)) for a in self.nb])
        self.tabs = []
        for off in range(0,n,8):
            b = [0]*256
            for m in range(1,256):
                j = off+(m&-m).bit_length()-1
                b[m] = b[m&(m-1)] | (self.u[j] if j<n else 0)
            self.tabs.append(np.array(b,dtype=np.uint32))
        self.cache = {}

    def expand(self,T):
        E = self.tabs[0][T&255]
        for i,b in enumerate(self.tabs[1:],1):
            E |= b[(T>>(8*i))&255]
        return E

    def trap(self,s,h):
        T = np.full((self.n,)*h,s,dtype=np.uint32)
        safe = np.array([self.full ^ a for a in self.f],dtype=np.uint32)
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

    def station(self,K):
        L = []
        for s in K:
            v = 0
            for c in comps(self.U,s):
                if c not in self.cache:
                    self.cache[c] = bool(self.trap(c,2).any())
                if self.cache[c]:
                    v |= c
            L.append(v)
        return L

    def guards(self):
        K = self.station([self.full ^ a for a in self.f])
        history = [tuple(K)]
        while any(K):
            P = list(map(int,self.expand(np.array(K,dtype=np.uint32))))
            S = K.copy()
            for v,ne in enumerate(self.nb):
                for w in ne:
                    S[v] &= P[w]
            L = self.station(S)
            if L == K:
                break
            history.extend((tuple(S),tuple(L)))
            K = L
        return history

# Two distinct robber refuges across a forced switch edge. In F each
# gateway sees exactly the closed neighborhood of one Petersen vertex.
P = list(combinations(range(5),2))
F = [0]*23
for offset,g in ((0,20),(10,21)):
    for i,j in combinations(range(10),2):
        if set(P[i]).isdisjoint(P[j]):
            edge(F,offset+i,offset+j)
    for i in bits(1|(F[offset]>>offset)):
        edge(F,g,offset+i)
edge(F,20,21)
edge(F,20,22)
U = F.copy()
optional = []
for off,g in ((0,20),(10,21)):
    for i in range(off,off+10):
        if not (F[g]>>i)&1:
            edge(U,i,g)
            optional.append((i,g))
H = Game(F,U).guards()
print("two-refuge interval forced,possible masks:",F,U,sep="\n")
print("history as (#states,#nonempty,K20,K21):",
      [(sum(a.bit_count() for a in t),sum(map(bool,t)),t[20],t[21]) for t in H])
print("all initial guard masks",H[0])
print("upper completion P1..P6",paths(U),flush=True)
# Check every completion. The partial result did not require a P6 filter.
hist = Counter()
cert = None
for m in range(1<<len(optional)):
    A = F.copy()
    for j in bits(m):
        edge(A,*optional[j])
    if has6(A):
        continue
    L = Game(A).guards()
    hist[max(a.bit_count() for a in A),sum(map(bool,L[0])),sum(map(bool,L[-1]))] += 1
    if all(L[0]) and cert is None:
        cert = m,L,paths(A),A
print("P6-free completions by (Delta,number of stationary failures,number of switch survivors)",
      sorted(hist.items()),"total",sum(hist.values()),"strict complete example",cert,flush=True)

# Look for missing hard residuals via all 12-vertex graphs with a
# semiregular order-3 automorphism. Four size-3 orbits. Enumerate
# cross-orbit traces modulo independent rotations: an unbalanced
# trace (weight 1 or 2) has a unique exceptional coordinate that can
# be normalized to 0 on each edge of a spanning forest of such pairs.
pairs = list(combinations(range(4),2))
R0 = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)
def graph(A):
    g = nx.Graph()
    g.add_nodes_from(range(len(A)))
    g.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if i<j)
    return g

def extend(A,m):
    r = len(A)
    B = list(A)+[0,0]
    edge(B,r,r+1)
    for j in bits(m):
        edge(B,r+1,j)
    return B

def viable(A):
    # Precompute forbidden traces induced by v-x-a-b-c-d and by
    # one new vertex completing a P6 on five old vertices.
    n = len(A)
    z = np.arange(1<<n)
    ok = z!=0
    for sub in combinations(range(n),4):
        S = sum(1<<i for i in sub)
        ds = [(i,(A[i]&S).bit_count()) for i in sub]
        if sorted(d for i,d in ds)==[1,1,2,2]:
            for i,d in ds:
                if d==1:
                    ok[(z&S)==1<<i] = False
    return [int(m) for m in np.flatnonzero(ok)
            if not has6(B:=extend(A,int(m))) and Game(B).trap((1<<n)-1,2).any()]

from itertools import product, permutations
counts = Counter()
classes = {}
# Permute layer labels first: canonicalize the weight specification
# including internal orbit edges, without assuming phase symmetries.
def tree_edges(weights):
    part = list(range(4))
    forced = set()
    for k,(i,j) in enumerate(pairs):
        if weights[k] not in (1,2):
            continue
        if part[i]!=part[j]:
            forced.add(k)
            a,b = part[i],part[j]
            part = [a if x==b else x for x in part]
    return forced

seen = set()
per = list(permutations(range(4)))
for w in product(range(4),repeat=6):
    for inn in range(16):
        key = (w,inn)
        if key in seen:
            continue
        for p in per:
            t = [0]*6
            for k,(i,j) in enumerate(pairs):
                t[pairs.index(tuple(sorted((p[i],p[j]))))] = w[k]
            seen.add((tuple(t),sum(((inn>>i)&1)<<p[i] for i in range(4))))
        if min(2*(inn>>i&1)+sum(w[k] for k,ij in enumerate(pairs) if i in ij) for i in range(4))==0:
            continue
        forest = tree_edges(w)
        opts = [([0] if d==0 else [7] if d==3 else
                 [1 if d==1 else 6] if k in forest else
                 [1,2,4] if d==1 else [6,5,3]) for k,d in enumerate(w)]
        for traces in product(*opts):
            A = [0]*12
            for i in range(4):
                if inn>>i&1:
                    for j,k in combinations(range(3),2):
                        edge(A,3*i+j,3*i+k)
            for (i,j),m in zip(pairs,traces):
                for a in range(3):
                    for b in bits(m):
                        edge(A,3*i+a,3*j+(a+b)%3)
            counts["graphs (phase reps, possibly repeated isomorphism types)"] += 1
            if len(list(comps(A,4095)))!=1 or has6(A):
                continue
            counts["connected P6-free"] += 1
            if any((A[i]|1<<i|A[j]|1<<j)==4095 for i,j in combinations(range(12),2)):
                continue
            if not Game(A).trap(4095,2).any():
                continue
            counts["hard"] += 1
            g = graph(A)
            sig = tuple(sorted((g.degree(i),nx.triangles(g,i)) for i in g))
            group = classes.setdefault(sig,[])
            if not any(nx.is_isomorphic(g,h) for h,B in group):
                group.append((g,tuple(A)))
                print("order3-symmetric hard core",A,"viable",viable(A),
                      "is R0",nx.is_isomorphic(g,graph(R0)),flush=True)
print("order3-symmetric scan",counts,"distinct hard",sum(map(len,classes.values())))
```
