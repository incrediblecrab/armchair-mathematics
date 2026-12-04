```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

cores = [
    (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
    (590,1173,2339,1137,2218,796,2441,850,1252,3233,2826,1620),
]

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

def paths(A,first=False):
    count = [0]*6
    def dfs(i,path,av):
        count[len(path)-1] += 1
        if len(path)==6:
            return path
        for j in bits(av&A[i]):
            p = dfs(j,path+(j,),av & ~A[i])
            if first and p:
                return p
    for i in range(len(A)):
        p = dfs(i,(i,),((1<<len(A))-1)^(1<<i))
        if first and p:
            return p
    return None if first else (count[0],*(c//2 for c in count[1:]))

def attach(R,M,q=0):
    r = len(R)
    A = list(R)+[0]*(len(M)+q+1)
    for i,m in enumerate(M,r+1):
        edge(A,r,i)
        for j in bits(m):
            edge(A,i,j)
    return A

class Game:
    def __init__(self,F,U=None):
        U = F if U is None else U
        self.n = n = len(F)
        self.full = (1<<n)-1
        self.U = U
        self.f = [a|1<<i for i,a in enumerate(F)]
        self.nb = [list(bits(a)) for a in self.f]
        width = max(map(len,self.nb))
        self.ix = np.array([a+[a[0]]*(width-len(a)) for a in self.nb])
        self.tabs = []
        for off in range(0,n,8):
            b = [0]*256
            for m in range(1,256):
                j = off+(m&-m).bit_length()-1
                b[m] = b[m&(m-1)] | ((U[j]|1<<j) if j<n else 0)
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
            for c in components(self.U,s):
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

def types(R):
    # v-x-a-b-c-d forbids a singleton endpoint trace on an induced P4.
    z = np.arange(4096)
    ok = z!=0
    for sub in combinations(range(12),4):
        S = sum(1<<i for i in sub)
        ds = [(R[i]&S).bit_count() for i in sub]
        if sorted(ds)==[1,1,2,2]:
            for i,d in zip(sub,ds):
                if d==1:
                    ok[(z&S)==1<<i] = False
    return [0]+[int(m) for m in np.flatnonzero(ok)
                if not paths(A:=attach(R,[int(m)]),True) and Game(A).trap(4095,2).any()]

def pair_table(R,ms):
    table = {}
    for a,b in combinations_with_replacement(ms,2):
        flags = 0
        for e in (0,1):
            A = attach(R,[a,b])
            if e:
                edge(A,13,14)
            if not paths(A,True) and Game(A).trap(4095,2).any():
                flags |= 1<<e
        table[a,b] = table[b,a] = flags
    return table

def certify(F,U,H):
    if all(H[-1]):
        game = Game(F,U)
        T = game.trap(game.full,3)
        p = list(combinations_with_replacement(range(len(F)),3))
        masks = [int(T[t]) for t in p]
        print("surviving guard interval: unrestricted relaxed coverage",sum(map(bool,masks)),len(p))
        if F==U and all(masks):
            print("full graph, P1..P6, lexicographic evasion masks",F,paths(F),masks,flush=True)

for ci,R in enumerate(cores):
    ms = types(R)
    tab = pair_table(R,ms)
    G = nx.Graph()
    G.add_nodes_from(range(12))
    G.add_edges_from((i,j) for i in range(12) for j in bits(R[i]) if j>i)
    autos = nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()
    perms = {tuple(sum(1<<p[j] for j in bits(m)) for m in ms) for p in autos}
    print("core",ci,"path counts",paths(R),"ms",ms,"trace action",len(perms),
          "pair flags",[[tab[a,b] for b in ms] for a in ms],flush=True)

    for d in range(5,11):
        labelled,orbits,confined = Counter(),Counter(),Counter()
        feasible = []
        seen = set()
        for M in combinations_with_replacement(ms,d):
            if M in seen or not any(M) or 1+max(m.bit_count() for m in M)>d:
                continue
            if max(R[i].bit_count()+sum(m>>i&1 for m in M) for i in range(12))>d:
                continue
            if any(not tab[a,b] for a,b in combinations(M,2)):
                continue
            orb = {tuple(sorted(t[ms.index(a)] for a in M)) for t in perms}
            seen.update(orb)
            A = attach(R,M)
            for i,j in combinations(range(d),2):
                if tab[M[i],M[j]]==2:
                    edge(A,13+i,13+j)
            h = max(a.bit_count() for a in A[13:])
            labelled[h] += len(orb)
            orbits[h] += 1
            if d==7 and Game(A).trap(4095,2).any():
                confined[h] += 1
            if h<=d:
                feasible.append((M,len(orb),A))
        print("d",d,"pre-forced-Delta profiles by required X degree (labeled/orbits)",
              sorted(labelled.items()),sorted(orbits.items()),"feasible orbits",len(feasible),
              "d7 hard-confined orbit histogram",sorted(confined.items()),flush=True)
        for n in (22,23):
            q = n-13-d
            if q<0:
                continue
            dist = Counter()
            for M,mult,A in feasible:
                # The q other exterior vertices have no edges to R or v.
                # All q-q and q-X edges start undecided.
                F = A+[0]*q
                U = F.copy()
                for i,j in combinations(range(d+q),2):
                    if j>=d or tab[M[i],M[j]]&2:
                        edge(U,13+i,13+j)
                for i in range(n):
                    if F[i].bit_count()==d:
                        for j in list(bits(U[i]&~F[i])):
                            U[j] &= ~(1<<i)
                        U[i] = F[i]
                if len(list(components(U,(1<<n)-1)))!=1:
                    dist["no connected completion"] += mult
                    continue
                H = Game(F,U).guards()
                kind = ("stationary" if not all(H[0]) else "switch-only" if not all(H[-1]) else "survives")
                dist[kind] += mult
                print("order/profile",n,M,"orbit",mult,
                      "optional edges",sum((a^b).bit_count() for a,b in zip(F,U))//2,
                      kind,"(guard states,nonempty,K12 size) trace",
                      [(sum(s.bit_count() for s in t),sum(map(bool,t)),t[12].bit_count()) for t in H],
                      flush=True)
                certify(F,U,H)
            if feasible:
                print("n,d,profile outcomes",n,d,dist,flush=True)
```
