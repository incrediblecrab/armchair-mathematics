```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import base64, zlib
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

def components(A,s):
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

def paths(A,first=False):
    h = [0]*6
    def dfs(i,d,av):
        h[d] += 1
        if d==5:
            return True
        child = av & ~A[i]
        for j in bits(A[i]&av):
            if dfs(j,d+1,child) and first:
                return True
        return False
    for i in range(len(A)):
        if dfs(i,0,full^(1<<i)) and first:
            return True
    return False if first else (h[0],*(c//2 for c in h[1:]))

class Game:
    def __init__(self,F,U):
        self.F,self.U = F,U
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

    def stationary(self,K):
        L = []
        for s in K:
            a = 0
            for c in components(self.U,s):
                if c not in self.cache:
                    self.cache[c] = bool(self.trap(c,2).any())
                if self.cache[c]:
                    a |= c
            L.append(a)
        return L

    def solve(self):
        K = self.stationary([full^a for a in self.f])
        history = [tuple(K)]
        while any(K):
            P = list(map(int,self.expand(np.array(K,dtype=np.uint32))))
            S = K.copy()
            for v,ne in enumerate(self.nb):
                for w in ne:
                    S[v] &= P[w]
            L = self.stationary(S)
            if L==K:
                break
            history.extend((tuple(S),tuple(L)))
            K = L
        return history

# Keep the real 12-vertex hard component. On the other side of a
# possible guard switch, the robber has two groups not dominated by
# one roaming cop in the partial relaxation.
def box(parts=(2,3)):
    F = list(R)+[0]*11
    for x in X:
        edge(F,12,x)
        for j in bits(85):
            edge(F,x,j)
    p = 18
    for k,size in enumerate(parts):
        for i,j in combinations(range(p,p+size),2):
            edge(F,i,j)
        edge(F,13+k,p)
        p += size
    assert p==23
    U = F.copy()
    for i,j in combinations(range(12,23),2):
        edge(U,i,j)
    return F,U

def summary(H):
    return [(sum(s.bit_count() for s in t),sum(map(bool,t)),t[12],t[13]) for t in H]

def kind(H):
    return "stationary" if not all(H[0]) else "strict switch" if not all(H[-1]) else "open"

for partition in ((5,),(1,4),(2,3),(1,1,3),(1,2,2),(1,1,1,2),(1,1,1,1,1)):
    F,U = box(partition)
    H = Game(F,U).solve()
    print("Y group sizes",partition,kind(H),"history (states,nonempty,K12,K13)",summary(H),flush=True)

F,U = box()
assert len(list(components(F,full)))==1
g = Game(F,U)
H = g.solve()
print("main interval forced and possible adjacency",F,U,sep="\n")
print("parked K masks",H[0])
print("guard 12, after switch to each x separately",
      [(x,H[0][12] & int(g.expand(np.array(H[0][x],dtype=np.uint32)))) for x in X])
print("full switch/park layers at guard 12",[t[12] for t in H])
print("two roamers confined to trace 85, surviving ordered-pair states",
      sum(int(t).bit_count() for t in g.trap(85,2).flat))

# Refine only the five incident bits 12--Y, without ever treating an
# undecided cop edge as legal. Include every refinement compatible
# with the explicit completion in which all five are present.
incident = Counter()
for m in range(32):
    A = F.copy()
    for j in bits(m):
        edge(A,12,18+j)
    HH = Game(A,U).solve()
    incident[m.bit_count(),kind(HH)] += 1
print("incident-edge refinement spectrum",sorted(incident.items()),flush=True)

# A fully specified subfamily of the same interval: X independent,
# complete X--Y, optional 12--Y and optional edges across the two
# Y groups. There are exactly 2^(5+6) distinct labeled graphs.
A0 = F.copy()
for x in X:
    for y in Y:
        edge(A0,x,y)
opt = [(12,y) for y in Y]+[(i,j) for i in (18,19) for j in (20,21,22)]
cf = [a|1<<i for i,a in enumerate(A0)]
pairs = list(combinations_with_replacement(range(23),2))
T2 = {(a,b):4095 & ~(cf[a]|cf[b]) for a,b in pairs}
# This is independent of every optional edge: they have both ends
# outside R. Check the stronger evasion condition allowing arbitrary
# destinations other than the robber itself.
replies = [(R[r]|1<<r)&s for (a,b),s in T2.items() for r in range(12) if r not in (a,b)]
assert all(T2.values()) and all(replies)
print("common two-cop lower certificate (pairs,states,destination checks,min replies)",
      len(T2),sum(s.bit_count() for s in T2.values()),len(replies),min(s.bit_count() for s in replies))
assert cf[0]|cf[6]|cf[13]==full

hist = Counter()
checks = set()
for m in range(1<<len(opt)):
    A = A0.copy()
    for k in bits(m):
        edge(A,*opt[k])
    assert all(not (a&~b or b&~c) for a,b,c in zip(F,A,U))
    assert max(a.bit_count() for a in A)==10
    extra = 5-(m&31).bit_count()
    if paths(A,True):
        hist[extra,"has P6"] += 1
        continue
    hist[extra,"P6-free, c=3"] += 1
    if extra not in checks:
        checks.add(extra)
        ga = Game(A,A)
        HH = ga.solve()
        T = ga.trap(full,3)
        masks = [int(T[p]) for p in combinations_with_replacement(range(23),3)]
        print("complete example opt-mask,extra,P1..P6,guard outcome,parked K12,covered triples",
              m,extra,paths(A),kind(HH),HH[0][12],sum(map(bool,masks)),flush=True)
        if all(masks):
            print("candidate",A,base64.b64encode(zlib.compress(np.array(masks,dtype='<u4').tobytes())).decode())
print("complete subfamily by exterior size in addition to R",sorted(hist.items()),flush=True)
```
