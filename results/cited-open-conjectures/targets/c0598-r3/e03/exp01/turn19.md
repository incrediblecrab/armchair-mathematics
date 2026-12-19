```python
from itertools import combinations as C, combinations_with_replacement as CW
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def component(A,S):
    seen = front = S & -S
    while front:
        z = 0
        for i in bits(front): z |= A[i]
        front = z & S & ~seen
        seen |= front
    return seen

def guardwin(A,R):
    while R:
        U = component(A,R)
        R ^= U
        while U & (U-1):
            for i in bits(U):
                N = (A[i] | 1<<i) & U
                if any(not N & ~(A[j] | 1<<j) for j in bits(N ^ (1<<i))):
                    U ^= 1<<i
                    break
            else:
                return False
    return True

def game(A,t,F):
    n = len(A)
    N = [z | 1<<i for i,z in enumerate(A)]
    I = [list(bits(z)) for z in N]
    T = np.full((n,)*t,F,dtype=np.uint32)
    for i in range(t):
        sh = [1]*t
        sh[i] = n
        T &= np.array([F & ~z for z in N],dtype=np.uint32).reshape(sh)
    rounds = 0
    while True:
        D = np.zeros_like(T)
        for i in bits(F):
            D |= ((T >> i) & 1)*np.uint32(N[i] & F)
        for i in range(t):
            X = np.moveaxis(D,i,0)
            D = np.moveaxis(np.stack([np.bitwise_and.reduce(X[J],axis=0) for J in I]),0,i)
        U = T & D
        if np.array_equal(U,T):
            return [int(T[p]) for p in CW(range(n),t)],rounds
        T = U
        rounds += 1

def pathsets(A):
    hist = Counter()
    def visit(a,v,k,W):
        if a < v: hist[k] += 1
        for w in bits(W & A[v]):
            visit(a,w,k+1,W & ~A[v] & ~(1<<w))
    for v in range(len(A)):
        visit(v,v,1,((1<<len(A))-1) ^ (1<<v))
    return hist

def hole(A,S,lengths):
    for k in lengths:
        for q in C(bits(S),k):
            Q = sum(1<<v for v in q)
            if all((A[v]&Q).bit_count()==2 for v in q) and component(A,Q)==Q:
                cyc = [q[0], min(bits(A[q[0]]&Q))]
                while len(cyc)<k:
                    cyc.append(next(bits((A[cyc[-1]]&Q) & ~(1<<cyc[-2]))))
                return tuple(cyc)
    return ()

def expand(B,m):
    labels = list(range(len(B))) + list(bits(m))
    return tuple(sum(1<<j for j,y in enumerate(labels) if B[x]>>y & 1) for x in labels)

def aut(B):
    G = nx.Graph()
    G.add_nodes_from(range(len(B)))
    G.add_edges_from((i,j) for i,z in enumerate(B) for j in bits(z) if i<j)
    return [tuple(1<<p[i] for i in G) for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]

K0 = (3602,2437,1610,3348,809,3280,2852,1826,218,213,173,107)
K1 = (3618,2437,1802,3220,2856,1425,3968,618,118,213,109,91)
K2 = (7186,4997,3594,6484,1833,6800,5768,3426,154,118,213,173,107)
print("13-core, degree cap 6, available connector incidences",
      sum(6-z.bit_count() for z in K2),"needed at least",6*2,flush=True)

# Produce a sharp positive control for the actual two-cycle/guard acceptance
# test. The extensions here are only calibration; unrestricted order exclusions
# are those of the preceding SAT and residual searches.
P = list(C(range(5),2))
Petersen = tuple(sum(1<<j for j,q in enumerate(P) if not set(p)&set(q)) for p in P)
controls = []
for name,B in [("Petersen",Petersen),("12-core A",K0),("12-core B",K1)]:
    group = aut(B)
    seen = set()
    for d in range(len(B)+1):
        tally = Counter()
        for D in C(range(len(B)),d):
            m = sum(1<<i for i in D)
            if m in seen: continue
            orbit = {sum(p[i] for i in D) for p in group}
            seen.update(orbit)
            tally["orbits"] += 1
            A = expand(B,m)
            n = len(A)
            F = (1<<n)-1
            N = [z | 1<<i for i,z in enumerate(A)]
            if any(guardwin(A,F & ~(N[i]|N[j])) for i,j in C(range(n),2)):
                continue
            tally["surviving_orbits"] += 1
            tally["surviving_masks"] += len(orbit)
            h = pathsets(A)
            assert h[5] and max(h)==5
            T,r3 = game(A,3,F)
            U,r2 = game(A,2,F)
            assert not any(T) and all(U)
            cy = hole(A,F,(5,))
            assert cy
            witnesses = []
            for i in range(5):
                a,b = cy[i],cy[(i+2)%5]
                q = hole(A,F & ~(N[a]|N[b]),(4,5,6))
                assert q
                witnesses.append(q)
            if not any(z[1]==name for z in controls):
                controls.append((n,name,D,A,cy,witnesses,h,U,r2,T,r3))
        if tally["surviving_orbits"]:
            print(name,"first passing order",len(B)+d,"duplication count",d,dict(tally),flush=True)
            break
    else:
        print(name,"no duplication mask passes the two-guard filter",flush=True)

n,name,D,A,cy,witnesses,h,U,r2,T,r3 = min(controls,key=lambda z:z[0])
F=(1<<n)-1
N=[z|1<<i for i,z in enumerate(A)]
parked=Counter()
for a,b in C(range(n),2):
    Q,_=game(A,1,F&~(N[a]|N[b]))
    parked["two_fixed_fail" if all(Q) else "two_fixed_win"]+=1
for a in range(n):
    Q,_=game(A,2,F&~N[a])
    parked["one_fixed_fails" if all(Q) else "one_fixed_wins"]+=1
print("sharp guard-filter control:",name,"duplicate labels",D,"adjacency masks",A,
      "anchor",cy,"exterior holes by cyclic diagonal",witnesses,
      "P2..P6",[h[k] for k in range(2,7)],flush=True)
print("two cops: placements/covered/evading states/strict iterations",
      len(U),sum(map(bool,U)),sum(z.bit_count() for z in U),r2,
      "three cops:",len(T),sum(map(bool,T)),sum(z.bit_count() for z in T),r3,
      "stationary guard games",dict(parked),flush=True)
```
