```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import base64, zlib, random
import numpy as np

R0 = (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118)
R1 = (590,1173,2339,1137,2218,796,2441,850,1252,3233,2826,1620)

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
            u = 0
            for i in bits(t):
                u |= A[i]
            t = u & s & ~c
            c |= t
        yield c
        s ^= c

def paths(A):
    h = [0]*6
    def dfs(i,d,av):
        h[d] += 1
        if d<5:
            for j in bits(A[i]&av):
                dfs(j,d+1,av & ~A[i])
    for i in range(len(A)):
        dfs(i,0,((1<<len(A))-1)^(1<<i))
    return (h[0],*(c//2 for c in h[1:]))

class Game:
    def __init__(self,F,U):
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
        safe = np.array([self.full^a for a in self.f],dtype=np.uint32)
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
        K = self.stationary([self.full^a for a in self.f])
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

def envelope(ci,M):
    R = (R0,R1)[ci]
    F = list(R)+[0]*11
    for i,m in enumerate(M,13):
        put(F,12,i)
        for j in bits(m):
            put(F,i,j)
    U = F.copy()
    for i,j in combinations(range(10),2):
        put(U,13+i,13+j)
        if (ci==0 and M[i]!=M[j]) or (ci==1 and bool(M[i])!=bool(M[j])):
            put(F,13+i,13+j)
    assert max(a.bit_count() for a in F)<=10
    for i,a in enumerate(F):
        if a.bit_count()==10:
            for j in list(bits(U[i]&~a)):
                U[j] &= ~(1<<i)
            U[i] = a
    return tuple(F),tuple(U)

def hull(boxes):
    F,U = map(list,boxes[0])
    for A,B in boxes[1:]:
        for j in range(len(F)):
            F[j] &= A[j]
            U[j] |= B[j]
    return tuple(F),tuple(U)

def kind(H):
    return "stationary" if not all(H[0]) else "strict switch" if not all(H[-1]) else "open"

def summarize(H):
    return [(sum(x.bit_count() for x in t),sum(map(bool,t)),t[12].bit_count()) for t in H]

def exact(A):
    g = Game(A,A)
    p = list(combinations_with_replacement(range(len(A)),3))
    T = g.trap(g.full,3)
    masks = [int(T[t]) for t in p]
    h = paths(A)
    if all(masks) and h[-1]==0:
        print("candidate adjacency, P1..P6, lex triple masks compressed little-endian uint32",
              A,h,base64.b64encode(zlib.compress(np.array(masks,dtype='<u4').tobytes())).decode())
    return h,sum(map(bool,masks)),len(p)

# The extrema of a union of genuine degree-feasible template boxes can
# be looser than each box. This models branching before all traces of
# N(v) are specified, with no change to the fully known residual R.
types = (85,106,420,1554,2696,3329)
pairs = [(0,m) for m in types]+[(a,b) for a,b in combinations(types,2) if not a&b]
assert len(pairs)==9
full = (1<<23)-1
stats = Counter()
samples = {}
def test(ci,Ms,descriptor):
    F,U = hull([envelope(ci,M) for M in Ms])
    if len(list(components(F,full)))!=1:
        stats[ci,"disconnected forced graph"] += 1
        return
    g = Game(F,U)
    H = g.solve()
    k = kind(H)
    stats[ci,k] += 1
    if k=="strict switch" and ci not in samples:
        samples[ci] = (descriptor,Ms,F,U,H)
        print("strict anchored interval:",ci,descriptor,"profiles",Ms,
              "F,U,initial K",F,U,H[0],"trace",summarize(H),flush=True)
        for M in Ms:
            A,_ = envelope(ci,M)
            print("  lower template completion",exact(A),flush=True)
    if k=="open" and stats[ci,k]<=3:
        T = g.trap(full,3)
        p = list(combinations_with_replacement(range(23),3))
        print("first open interval",ci,descriptor,summarize(H),"unrestricted RELAXED coverage",
              sum(bool(T[t]) for t in p),len(p),flush=True)

for i,(a,b) in enumerate(pairs):
    M = (a,)*5+(b,)*5
    for j in range(i,len(pairs)):
        c,d = pairs[j]
        for t in range(6):
            N = (c,)*t+(d,)*(5-t)+(c,)*(5-t)+(d,)*t
            test(0,[M,N],(i,j,t))
print("all R0 two-template relative intersections (simultaneous X relabeling)",stats,flush=True)

# Rebuild all 16 labeled R1 degree-10 profiles, not just five orbit reps.
r1types = [0,1620,2826,3233,3668,3745,3850]
templates = []
for M in combinations_with_replacement(r1types,10):
    if not any(M) or any(R1[j].bit_count()+sum(m>>j&1 for m in M)>10 for j in range(12)):
        continue
    if any(1+m.bit_count()+sum(bool(m)!=bool(a) for a in M)>10 for m in M):
        continue
    templates.append(M)
assert len(templates)==16
rng = random.Random(2610362901)
for rep in range(720):
    Ms = [rng.choice(templates)]
    for j in range(1+(rep%4==0)):
        N = list(rng.choice(templates))
        if rep%3==0:
            rng.shuffle(N)
        else:
            for _ in range(1+rep%5):
                a,b = rng.sample(range(10),2)
                N[a],N[b] = N[b],N[a]
        Ms.append(tuple(N))
    test(1,Ms,rep)
print("merged branch-hull outcomes",sorted(stats.items()),flush=True)
```
