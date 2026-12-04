```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx
import numpy as np
import base64, zlib

R0 = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)
R1 = (590,1173,2339,1137,2218,796,2441,850,1252,3233,2826,1620)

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
        t = c = s & -s
        while t:
            u = 0
            for i in bits(t):
                u |= A[i]
            t = u & s & ~c
            c |= t
        yield c
        s ^= c

def paths(A):
    count = [0]*6
    def dfs(i,d,av):
        count[d] += 1
        if d<5:
            for j in bits(A[i]&av):
                dfs(j,d+1,av & ~A[i])
    for i in range(len(A)):
        dfs(i,0,((1<<len(A))-1)^(1<<i))
    return (count[0],*(c//2 for c in count[1:]))

def attach(A,M,q=0):
    r = len(A)
    B = list(A)+[0]*(len(M)+q+1)
    for i,m in enumerate(M,r+1):
        edge(B,r,i)
        for j in bits(m):
            edge(B,i,j)
    return B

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
            for c in comp(self.U,s):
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

def classify(H):
    return "stationary win" if not all(H[0]) else "switch-only win" if not all(H[-1]) else "open"

# Close the surviving degree-9 interval, including the exterior vertex 22.
M = (0,0,0,1620,1620,2826,2826,3233,3233)
base = attach(R1,M,1)
for i in range(13,16):
    for j in range(16,22):
        edge(base,i,j)
opt = list(combinations((13,14,15,22),2))
def completion(mask):
    A = base.copy()
    for j in bits(mask):
        edge(A,*opt[j])
    return A

status = Counter()
valid = []
for m in range(64):
    A = completion(m)
    if max(a.bit_count() for a in A)>9:
        status["degree"] += 1
    elif len(list(comp(A,(1<<23)-1)))!=1:
        status["disconnected"] += 1
    elif (counts:=paths(A))[-1]:
        status["induced P6"] += 1
    else:
        valid.append(m)
        g = Game(A)
        H = g.guards()
        T = g.trap(g.full,3)
        T2 = g.trap(4095,2)
        triples = [int(T[p]) for p in combinations_with_replacement(range(23),3)]
        status[classify(H),sum(map(bool,H[0])),sum(map(bool,triples)),
               sum(bool(T2[p]) for p in combinations_with_replacement(range(23),2))] += 1
        if all(triples):
            print("COUNTEREXAMPLE adjacency,P1..P6,lex triple masks zlib/base64 <u4",
                  A,counts,base64.b64encode(zlib.compress(np.array(triples,dtype="<u4").tobytes())).decode())
print("q=1 branch, optional edges in bit order",opt,
      "complete (outcome,#nonempty parked guards,#covered triples,#covered pairs confined to R) or structural exclusion",
      status,"valid masks",valid,flush=True)

intervals = Counter()
example = {}
for color in product(range(3),repeat=6):
    lo = sum((x==2)<<i for i,x in enumerate(color))
    hi = sum((x!=0)<<i for i,x in enumerate(color))
    if not any((lo&m)==lo and (hi&m)==m for m in valid):
        continue
    H = Game(completion(lo),completion(hi)).guards()
    kind = classify(H)
    intervals[(hi^lo).bit_count(),kind] += 1
    if kind not in example or (hi^lo).bit_count()>(example[kind][0]^example[kind][1]).bit_count():
        example[kind] = lo,hi,H
print("all subintervals with a valid completion",sorted(intervals.items()))
for k,(lo,hi,H) in example.items():
    print("widest example",k,lo,hi,[(sum(s.bit_count() for s in t),sum(map(bool,t))) for t in H])
print(flush=True)

# Generate every 13-vertex residual obtainable by one extension of R0
# or R1, not assuming its new vertex is dominated. Deduplicate exactly.
def graph(A):
    g = nx.Graph()
    g.add_nodes_from(range(len(A)))
    g.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if j>i)
    return g

def aut(A):
    g = graph(A)
    return list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())

def image(m,p):
    return sum(1<<p[j] for j in bits(m))

def trace_reps(A,with_leaf):
    n = len(A)
    z = np.arange(1<<n)
    ok = z!=0
    # Delete the new vertex x from an induced P6 containing x.
    for sub in combinations(range(n),5):
        S = sum(1<<i for i in sub)
        cc = list(comp(A,S))
        if len(cc)>2:
            continue
        ends = []
        for c in cc:
            ds = [(i,(A[i]&c).bit_count()) for i in bits(c)]
            if len(ds)>1 and (max(d for i,d in ds)>2 or sum(d==1 for i,d in ds)!=2):
                break
            ends.append([i for i,d in ds if d<=1])
        else:
            for pp in product(*ends):
                ok[(z&S)==sum(1<<i for i in pp)] = False
    if with_leaf:
        # A P6 also using the leaf v must start v-x-a-b-c-d.
        for sub in combinations(range(n),4):
            S = sum(1<<i for i in sub)
            ds = [(A[i]&S).bit_count() for i in sub]
            if sorted(ds)==[1,1,2,2]:
                for i,d in zip(sub,ds):
                    if d==1:
                        ok[(z&S)==1<<i] = False
    group = aut(A)
    seen = set()
    for m in map(int,np.flatnonzero(ok)):
        if m not in seen:
            orbit = sorted({image(m,p) for p in group})
            seen.update(orbit)
            yield m,orbit

def extend(A,m):
    B = list(A)+[0]
    for j in bits(m):
        edge(B,len(A),j)
    return tuple(B)

hard = {}
cnt = Counter()
for ci,R in enumerate((R0,R1)):
    for m,orb in trace_reps(R,False):
        cnt[ci,"extension masks"] += len(orb)
        B = extend(R,m)
        if max(a.bit_count() for a in B)>9 or not Game(B).trap(8191,2).any():
            continue
        G = graph(B)
        sig = tuple(sorted((G.degree(i),nx.triangles(G,i)) for i in G))
        bucket = hard.setdefault(sig,[])
        if any(nx.is_isomorphic(G,g) for g,_,_,_ in bucket):
            continue
        bucket.append((G,ci,m,B))
print("13-residual extension census",cnt,"distinct hard Delta<=9",sum(map(len,hard.values())),flush=True)
ledger = []
for bucket in hard.values():
    for G,ci,m,B in bucket:
        v = []
        for a,orbit in trace_reps(B,True):
            if a.bit_count()>8 or any(B[i].bit_count()>=9 for i in bits(a)):
                continue
            if any((a|1<<j|B[j])==8191 for j in range(13)):
                continue
            C = attach(B,[a])
            if Game(C).trap(8191,2).any():
                v.extend(orbit)
        if v:
            ledger.append((ci,m,sorted(v)))
print("new viable 13-residuals as (12-seed index, extension mask, viable connector masks at Delta<=9)",
      len(ledger),ledger,flush=True)
```
