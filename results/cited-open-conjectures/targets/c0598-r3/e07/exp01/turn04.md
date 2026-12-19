```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx
import numpy as np
import random

R = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def put(A,i,j):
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

def graph(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if i<j)
    return G

def masks(G):
    nodes = list(G)
    return tuple(sum(1<<j for j,y in enumerate(nodes) if G.has_edge(x,y)) for x in nodes)

def autos(A):
    G = graph(A)
    return list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())

def image(m,p):
    return sum(1<<p[j] for j in bits(m))

class Game:
    def __init__(self,F,U=None):
        U = F if U is None else U
        self.n = n = len(F)
        self.full = (1<<n)-1
        self.U = U
        self.f = [s|1<<i for i,s in enumerate(F)]
        self.u = [s|1<<i for i,s in enumerate(U)]
        self.nb = [list(bits(s)) for s in self.f]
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

def attached(A,M):
    r = len(A)
    B = list(A)+[0]*(len(M)+1)
    for i,m in enumerate(M,r+1):
        put(B,r,i)
        for j in bits(m):
            put(B,i,j)
    return B

def outcome(H):
    return "stationary" if not all(H[0]) else "switch-only" if not all(H[-1]) else "survives"

ms = [0,85,106,420,1554,2696,3329]
perms = {tuple(image(m,p) for m in ms) for p in autos(R)}
print("trace action",len(perms),flush=True)
for n in (22,23):
    for d in range(5,n-12):
        q = n-13-d
        hist = Counter()
        B = set()
        for M in combinations_with_replacement(ms,d):
            if not any(M) or any(R[i].bit_count()+sum(m>>i&1 for m in M)>d for i in range(12)):
                continue
            h = max(1+m.bit_count()+d-M.count(m) for m in M)
            hist[h] += 1
            if h<=d:
                B.add(M)
        print("n,d,unrestricted extra exterior order,required degree histogram",n,d,q,sorted(hist.items()),flush=True)
        while B:
            M = min(B)
            orb = {tuple(sorted(t[ms.index(a)] for a in M)) for t in perms}
            assert orb<=B
            B -= orb
            for stage in range(3):
                F = attached(R,M)+[0]*q
                U = F.copy()
                for i,j in combinations(range(d+q),2):
                    put(U,13+i,13+j)
                    if stage and j<d and M[i]!=M[j]:
                        put(F,13+i,13+j)
                if stage==2:
                    for i in range(n):
                        if F[i].bit_count()==d:
                            for j in list(bits(U[i]&~F[i])):
                                U[j] &= ~(1<<i)
                            U[i] = F[i]
                H = Game(F,U).guards()
                print("orbit",M,len(orb),"stage",stage,"optional edges",sum((a^b).bit_count() for a,b in zip(F,U))//2,
                      outcome(H),[(sum(s.bit_count() for s in t),sum(map(bool,t)),t[12].bit_count()) for t in H],flush=True)

# Generate all P6-free one-vertex extensions of each specified seed, up to
# seed automorphisms. Removing a vertex from an induced P6 leaves one or
# two path components; its neighbors are exactly one endpoint of each.
def extensions(A):
    n = len(A)
    ok = np.ones(1<<n,dtype=bool)
    integers = np.arange(1<<n)
    for sub in combinations(range(n),5):
        S = sum(1<<i for i in sub)
        cc = list(comps(A,S))
        if len(cc)>2:
            continue
        endpoints = []
        for c in cc:
            ds = [(i,(A[i]&c).bit_count()) for i in bits(c)]
            if len(ds)>1 and (max(d for i,d in ds)>2 or sum(d==1 for i,d in ds)!=2):
                break
            endpoints.append([i for i,d in ds if d<=1])
        else:
            for p in product(*endpoints):
                ok[(integers&S)==sum(1<<i for i in p)] = False
    ok[0] = False
    aut = autos(A)
    seen = set()
    for m in map(int,np.flatnonzero(ok)):
        if m not in seen:
            seen.update(image(m,p) for p in aut)
            B = list(A)+[0]
            for j in bits(m):
                put(B,n,j)
            yield tuple(B)

def has6(A):
    def go(i,d,av):
        nxt = A[i]&av
        if d==1:
            return bool(nxt)
        av &= ~A[i]
        return any(go(j,d-1,av) for j in bits(nxt))
    return any(go(i,5,((1<<len(A))-1)^(1<<i)) for i in range(len(A)))

def add(groups,A):
    g = graph(A)
    sig = tuple(sorted((g.degree(i),nx.triangles(g,i)) for i in g))
    bucket = groups.setdefault(sig,[])
    if not any(nx.is_isomorphic(g,h) for h,B in bucket):
        bucket.append((g,A))

P = masks(nx.petersen_graph())
eleven = {}
assert not has6(P)
for A in extensions(P):
    add(eleven,A)
for seed in (R,masks(nx.icosahedral_graph())):
    for j in range(12):
        G = graph(seed)
        G.remove_node(j)
        A = masks(G)
        if not has6(A):
            add(eleven,A)
twelve = {}
total = 0
for group in eleven.values():
    for _,A in group:
        for B in extensions(A):
            total += 1
            if Game(B).trap(4095,2).any():
                add(twelve,B)
print("11-seeds/anchored 12-extensions/distinct hard 12-residuals",
      sum(map(len,eleven.values())),total,sum(map(len,twelve.values())),flush=True)

def viable(A):
    n = len(A)
    out = set()
    aut = autos(A)
    # First add x; then test adding v adjacent only to x.
    for B in extensions(A):
        m = B[-1]
        C = list(B)+[0]
        put(C,n,n+1)
        if not has6(C) and Game(C).trap((1<<n)-1,2).any():
            out.update(image(m,p) for p in aut)
    return sorted(out)
for group in twelve.values():
    for _,B in group:
        v = viable(B)
        print("hard residual",B,"viable",v,flush=True)

# Seek strict switching on partial branches containing the specified
# P6-free control. Even optional edges known absent in the control are
# legal robber edges. Keep R and the guard's incident edges fixed.
M = (85,)*5+(0,)*5
C = attached(R,M)
for i,j in product(range(13,18),range(18,23)):
    put(C,i,j)
rng = random.Random(261036290)
hist = Counter()
first = None
for rep in range(360):
    F = C.copy()
    U = C.copy()
    delprob,addprob = rng.randrange(101),rng.randrange(101)
    for i,j in combinations(range(23),2):
        if j<13 or i==12:
            continue
        if C[i]>>j&1:
            if rng.randrange(100)<delprob:
                F[i] &= ~(1<<j)
                F[j] &= ~(1<<i)
        elif rng.randrange(100)<addprob:
            put(U,i,j)
    if len(list(comps(F,(1<<23)-1)))!=1:
        hist["disconnected F; skipped"] += 1
        continue
    H = Game(F,U).guards()
    kind = outcome(H)
    hist[kind] += 1
    if kind=="switch-only" and first is None:
        first = F,U,H
print("control-containing interval classifications",hist,flush=True)
if first:
    print("first strict interval F,U,successive K",*first,sep="\n",flush=True)
```
