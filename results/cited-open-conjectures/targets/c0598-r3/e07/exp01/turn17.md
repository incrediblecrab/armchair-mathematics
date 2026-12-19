```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import base64, zlib
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def put(A,i,j):
    A[i] |= 1<<j
    A[j] |= 1<<i

def components(A,s):
    while s:
        c = t = s & -s
        while t:
            a = 0
            for i in bits(t):
                a |= A[i]
            t = a & s & ~c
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
        if dfs(i,0,((1<<len(A))-1)^(1<<i)) and first:
            return True
    return False if first else (h[0],*(c//2 for c in h[1:]))

full = (1<<23)-1
pairs = list(combinations_with_replacement(range(23),2))
qs = list(combinations_with_replacement(range(23),3))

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
                b[m] = b[m&(m-1)] | ((U[j]|1<<j) if j<23 else 0)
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

# Compress the stationary-failure proofs to a single closed relation
# schema for all 23 possible guard vertices of the 44-bit branch.
R = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)
X = range(13,18)
Hmask = full^4095
D = Hmask ^ sum(1<<x for x in X)
F = list(R)+[0]*11
for x in X:
    put(F,12,x)
    for i in bits(85):
        put(F,x,i)
for i,j in ((18,19),(20,21),(20,22),(21,22),(13,18),(14,20)):
    put(F,i,j)
U = F.copy()
for i,j in combinations(range(12,23),2):
    put(U,i,j)
N = [a|1<<i for i,a in enumerate(F)]
cert = Counter()
for v in range(23):
    S = D if v<12 else Hmask&~N[v] if v in X else 4095
    assert not S & N[v]
    Ssafe = {p:S&~(N[p[0]]|N[p[1]]) for p in pairs}
    # This stronger-than-necessary check allows even unrelated cop
    # destinations, provided neither is the current robber position.
    least = min(((U[r]|1<<r)&s).bit_count() for p,s in Ssafe.items()
                for r in bits(S) if r not in p)
    assert least and all(Ssafe.values())
    cert[S,len(Ssafe),sum(s.bit_count() for s in Ssafe.values()),least] += 1
print("stationary certificates on widest R interval: (refuge mask,pair placements,states,min replies): guards",
      sorted(cert.items()),flush=True)
g = Game(F,U)
h = g.guards()
assert all(h[0]) and not any(h[-1])
print("guard 12 (initial stationary,first switch,second stationary)",[t[12] for t in h[:3]],
      "relaxed three-cop relation empty",not g.trap(full,3).any(),flush=True)

# Enumerate the symmetric two-Petersen triangle box. Classify the
# actual games separately from the relaxed game on their edge hull.
P = list(combinations(range(5),2))
petersen = tuple(sum(1<<j for j,t in enumerate(P) if set(t).isdisjoint(s)) for s in P)
A0 = list(petersen)+[a<<10 for a in petersen]+[0]*3
for off,v in ((0,20),(10,21)):
    for i in bits(1|petersen[0]):
        put(A0,off+i,v)
for i,j in combinations((20,21,22),2):
    put(A0,i,j)
opt = [(off+i,v) for off,v in ((0,20),(10,21)) for i in range(10) if not A0[v]>>(off+i)&1]

stats = Counter()
support = []
for m in range(1<<len(opt)):
    A = A0.copy()
    for i in bits(m):
        put(A,*opt[i])
    if paths(A,True):
        continue
    g = Game(A,A)
    h = g.guards()
    c = None
    for k in (1,2,3):
        T = g.trap(full,k)
        if not T.any():
            c = k
            break
        assert T.all()
    if c is None:
        masks = [int(T[p]) for p in qs]
        print("candidate",A,paths(A),base64.b64encode(zlib.compress(np.array(masks,dtype='<u4').tobytes())).decode())
    N = g.f
    gamma = next(k for k in (1,2,3,4,5,6)
                 if any(not (full & ~__import__('functools').reduce(int.__or__,(N[i] for i in q)))
                        for q in combinations(range(23),k)))
    stats[max(a.bit_count() for a in A),gamma,c,sum(map(bool,h[0]))] += 1
    support.append((m,A,gamma,c))
print("two-Petersen triangle: all 4096 decisions, P6-free distribution by (Delta,gamma,c,#nonempty parked guards)",
      sorted(stats.items()),flush=True)
for label,sub in (("all",support),("gamma>=4",[z for z in support if z[2]>=4]),
                  ("c=3",[z for z in support if z[3]==3])):
    if not sub:
        print(label,"empty")
        continue
    F,U = sub[0][1].copy(),sub[0][1].copy()
    for _,A,_,_ in sub[1:]:
        for i in range(23):
            F[i] &= A[i]
            U[i] |= A[i]
    g = Game(F,U)
    h = g.guards()
    print(label,"supports",len(sub),"optional edges",sum((a^b).bit_count() for a,b in zip(F,U))//2,
          "states,nonempty,K20,K21",[(sum(s.bit_count() for s in t),sum(map(bool,t)),t[20],t[21]) for t in h],
          "relaxed unrestricted placement coverage",sum(bool(t) for t in (lambda T:(T[p] for p in qs))(g.trap(full,3))),flush=True)
```
