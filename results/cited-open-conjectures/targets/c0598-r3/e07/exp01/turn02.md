```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np
import shutil, importlib.util, tempfile, pathlib

src = r'''
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

R0 = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)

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
        f = c = s & -s
        while f:
            a = 0
            for i in bits(f):
                a |= A[i]
            f = a & s & ~c
            c |= f
        yield c
        s ^= c

def p6(A):
    def go(i,remaining,available):
        nxt = A[i] & available
        if remaining == 1:
            return bool(nxt)
        av = available & ~A[i]
        return any(go(j,remaining-1,av) for j in bits(nxt))
    full = (1<<len(A))-1
    return any(go(i,5,full ^ (1<<i)) for i in range(len(A)))

class Game:
    def __init__(self,F,U=None):
        U = F if U is None else U
        self.n = n = len(F)
        self.full = (1<<n)-1
        self.F,self.U = tuple(F),tuple(U)
        self.f = [a|1<<i for i,a in enumerate(F)]
        self.u = [a|1<<i for i,a in enumerate(U)]
        self.lists = [list(bits(a)) for a in self.f]
        width = max(map(len,self.lists))
        self.ix = np.array([a+[a[0]]*(width-len(a)) for a in self.lists])
        self.tabs = []
        for off in range(0,n,8):
            b = [0]*256
            for m in range(1,256):
                j = off+(m&-m).bit_length()-1
                b[m] = b[m&(m-1)] | (self.u[j] if j<n else 0)
            self.tabs.append(np.array(b,dtype=np.uint32))
        self.cache = {}

    def expand(self,T):
        E = self.tabs[0][T & 255]
        for i,b in enumerate(self.tabs[1:],1):
            E |= b[(T>>(8*i)) & 255]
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
            for v,ne in enumerate(self.lists):
                for w in ne:
                    S[v] &= P[w]
            L = self.station(S)
            if L == K:
                break
            history.extend((tuple(S),tuple(L)))
            K = L
        return history

def attached(R,M,pairs=()):
    r = len(R)
    A = list(R)+[0]*(len(M)+1)
    for i,m in enumerate(M,r+1):
        put(A,r,i)
        for j in bits(m):
            put(A,i,j)
    for i,j in pairs:
        put(A,i+r+1,j+r+1)
    return A

def viable(R):
    r = len(R)
    out = []
    for m in range(1,1<<r):
        A = attached(R,[m])
        # Every induced R-path a-b-c-d with only a in m
        # would give v-x-a-b-c-d. Test before the full DFS.
        non = ((1<<r)-1)^m
        ok = True
        for a in bits(m):
            s = R[a] & non
            z = non & ~s
            for b in bits(s):
                if any(R[c] & z & ~R[b] for c in bits(R[b]&z)):
                    ok = False
                    break
            if not ok:
                break
        if ok and not p6(A) and Game(A).trap((1<<r)-1,2).any():
            out.append(m)
    return out

def pair_table(R,ms):
    r = len(R)
    table = {}
    for i,a in enumerate(ms):
        for b in ms[i:]:
            flags = 0
            for e in (0,1):
                A = attached(R,[a,b],[(0,1)] if e else [])
                if not p6(A) and Game(A).trap((1<<r)-1,2).any():
                    flags |= 1<<e
            table[a,b] = table[b,a] = flags
    return table

def branches(R,ms,tab,d):
    r = len(R)
    cnt = Counter()
    def rec(M,start,deg):
        if len(M)==d:
            if not any(M):
                return
            cnt['multiset after R degrees/pair tests'] += 1
            base = [1+m.bit_count() for m in M]
            for i,j in combinations(range(d),2):
                if tab[M[i],M[j]]==2:
                    base[i] += 1
                    base[j] += 1
            cnt['required X degree',max(base)] += 1
            if max(base)<=d:
                yield M
            return
        for k in range(start,len(ms)):
            m = ms[k]
            if 1+m.bit_count()>d or any(not tab[m,a] for a in M):
                continue
            if any(deg[j]>=d for j in bits(m)):
                continue
            nextdeg = deg.copy()
            for j in bits(m):
                nextdeg[j] += 1
            yield from rec(M+(m,),k,nextdeg)
    yield from rec((),0,[a.bit_count() for a in R])
    yield cnt
'''
with tempfile.NamedTemporaryFile(mode="w",prefix="guard23_",suffix=".py",dir=".",delete=False) as f:
    f.write(src)
    print("helper",pathlib.Path(f.name).name)
exec(src)
print("optional local canon tools",[(s,shutil.which(s)) for s in ("geng","nauty-geng","labelg","nauty-labelg")],
      [(s,bool(importlib.util.find_spec(s))) for s in ("pynauty","igraph")],flush=True)

ms = [0]+viable(R0)
tab = pair_table(R0,ms)
print("trace order",ms,"pair flags 1=nonedge,2=edge,3=either")
for a in ms:
    print([tab[a,b] for b in ms])
for d in range(5,11):
    *B,h = branches(R0,ms,tab,d)
    print("delta",d,"pre/post degree",h,len(B),"sample",B[:2],flush=True)

# Look for the other viable order-12 residual under small edits, retaining
# isomorphism representatives. This is discovery, not a completeness argument.
def masks(g):
    g = nx.convert_node_labels_to_integers(g)
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
def graph(A):
    g = nx.Graph()
    g.add_nodes_from(range(len(A)))
    g.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if j>i)
    return g
ico = masks(nx.icosahedral_graph())
e = list(combinations(range(12),2))
classes = {}
def test(A):
    if p6(A) or not Game(A).trap(4095,2).any():
        return
    g = graph(A)
    sig = tuple(sorted((g.degree(i),nx.triangles(g,i)) for i in g))
    group = classes.setdefault(sig,[])
    if not any(nx.is_isomorphic(g,h) for h,B in group):
        group.append((g,tuple(A)))
for seed in (R0,ico):
    test(seed)
    for i,(a,b) in enumerate(e):
        A = list(seed)
        A[a] ^= 1<<b
        A[b] ^= 1<<a
        test(A)
        for c,d in e[:i]:
            A[c] ^= 1<<d
            A[d] ^= 1<<c
            test(A)
            A[c] ^= 1<<d
            A[d] ^= 1<<c
print("distinct P6-free three-or-more-cop cores in edit balls",sum(map(len,classes.values())),flush=True)
for group in classes.values():
    for g,B in group:
        v = viable(B)
        print("12-core",B,"viable",v,flush=True)
```
