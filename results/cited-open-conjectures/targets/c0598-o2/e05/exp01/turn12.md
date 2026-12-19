```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from time import monotonic
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def ext(A,m):
    n = len(A)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def components(A,m):
    while m:
        f = c = m & -m
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u&m&~c
            c |= f
        yield c
        m ^= c

def has_p6(A):
    def go(x,avail,left):
        opts = A[x]&avail
        if left==1:
            return bool(opts)
        return any(go(j,avail&~A[x],left-1) for j in bits(opts))
    return any(go(i,((1<<len(A))-1)^(1<<i),5) for i in range(len(A)))

def nxg(A):
    g=nx.empty_graph(len(A))
    g.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if i<j)
    return g

# Count unordered openings and their safe starts at every stage, but
# implement the universal simultaneous move on the ordered product.
def game(A,H,k):
    n=len(A)
    B=np.array([a | 1<<i for i,a in enumerate(A)],dtype=np.uint32)
    S=np.full((n,)*k,H,dtype=np.uint32)
    for i in range(k):
        S &= ~B.reshape((1,)*i+(n,)+(1,)*(k-i-1))
    ix=np.array([j for b in B for j in bits(int(b))])
    off=np.cumsum([0]+[int(b).bit_count() for b in B[:-1]])
    split=n//2
    def tab(bs):
        row=[0]
        for b in bs:
            row += [t|int(b) for t in row]
        return np.array(row,dtype=np.uint32)
    lo,hi=tab(B[:split]),tab(B[split:])
    ordered=tuple(np.array(list(combinations_with_replacement(range(n),k))).T)
    profile=[]
    while True:
        counts=[int(m).bit_count() for m in S[ordered]]
        profile.append((sum(counts),sum(bool(c) for c in counts),min(counts)))
        reach=lo[S&((1<<split)-1)] | hi[S>>split]
        for axis in range(k):
            reach=np.bitwise_and.reduceat(np.take(reach,ix,axis=axis),off,axis=axis)
        T=S&reach
        if np.array_equal(T,S):
            return len(counts),profile
        S=T

edges=[(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),
       (3,11),(3,12),(3,13),(4,14),(4,15),(4,16),(5,10),(5,13),(5,17),
       (6,9),(6,11),(6,16),(7,12),(7,15),(7,18),(8,16),(8,17),(8,18),
       (9,13),(9,15),(10,12),(10,14),(11,14),(11,17),(12,16),(13,18),
       (14,18),(15,17)]
R=[0]*19
for i,j in edges:
    R[i]|=1<<j
    R[j]|=1<<i
R=tuple(R)
p6sets=0
for ss in combinations(range(19),6):
    m=sum(1<<j for j in ss)
    if sorted((R[j]&m).bit_count() for j in ss)==[1,1,2,2,2,2] and len(list(components(R,m)))==1:
        p6sets+=1
F=(1<<19)-1
print("Robertson independent six-subset count:",p6sets,
      "graph6:",nx.to_graph6_bytes(nxg(R),header=False).decode().strip())
for k in (3,4):
    print("Robertson",k,"cops, openings and (states, nonempty openings, min starts) trace:",
          game(R,F,k),flush=True)
restricted=Counter()
for v in range(19):
    cc=list(components(R,F & ~(R[v] | 1<<v)))
    restricted[tuple((c.bit_count(),game(R,c,2)[1][-1]) for c in cc)]+=1
print("Robertson all-root confined two-cop fixed points:",dict(restricted),flush=True)

# Independent finite check of the order-10 starting classification in the
# needed P6-free class. No published classification or SAT is needed here.
# Root at a maximum-degree vertex v. One component K0 of K=G-N[v]
# must defeat a single cop even when each neighbor x is individually
# available to that cop. Enumerate actual completions after this test.
def one_evades(A,H):
    B=tuple(a|1<<i for i,a in enumerate(A))
    S=[H & ~b for b in B]
    while all(S):
        reach=[]
        for m in S:
            u=0
            for i in bits(m):
                u|=B[i]
            reach.append(u)
        T=[]
        for b,m in zip(B,S):
            for j in bits(b):
                m &= reach[j]
            T.append(m)
        if T==S:
            return True
        S=T
    return False

atlas=defaultdict(list)
for g in nx.graph_atlas_g():
    h=len(g)
    if 4<=h<=7:
        K=tuple(sum(1<<i for i in g[j]) for j in range(h))
        if all(K) and not has_p6(K):
            atlas[h].append(K)
seen=defaultdict(list)
P=nx.petersen_graph()
def record(G,stats):
    stats["valid labeled fold-free visits"]+=1
    deg=tuple(a.bit_count() for a in G)
    key=(len(G),tuple(sorted(deg)),tuple(sorted(sum((a&G[i]).bit_count() for i in bits(a)) for a in G)))
    g=nxg(G)
    if any(nx.is_isomorphic(g,g0) for g0 in seen[key]):
        return
    seen[key].append(g)
    stats["distinct graphs reaching full game"]+=1
    openings,trace=game(G,(1<<len(G))-1,2)
    if trace[-1][1]==openings:
        stats["distinct two-cop-evading graphs"]+=1
        print("Small hard core:",G,"is Petersen:",nx.is_isomorphic(g,P),
              "two-cop trace:",trace,flush=True)

start=monotonic()
for n in (8,9,10,11):
    stats=Counter()
    complete=True
    for d in range(3,n-4):
        h=n-1-d
        if not 4<=h<=7:
            continue
        for K in atlas[h]:
            if monotonic()-start>257:
                complete=False
                break
            if max(map(int.bit_count,K))>d:
                continue
            hard=[c for c in components(K,(1<<h)-1) if one_evades(K,c)]
            if not hard:
                continue
            root=h
            Kroot=ext(K,0)
            pool=[]
            for m in range(1,1<<h):
                if m.bit_count()>=d or any(K[i].bit_count()>=d for i in bits(m)):
                    continue
                if not has_p6(ext(Kroot,m|1<<root)):
                    pool.append(m)
            for ms in {tuple(m for m in pool if one_evades(ext(K,m),c)) for c in hard}:
                union=0
                for m in ms:
                    union |= m
                if any(not (union & c) for c in components(K,(1<<h)-1)):
                    continue
                if any(not (K[i]&~(K[j]|1<<j)) and
                       not any(m>>i&1 and not (m>>j&1) for m in ms)
                       for i in range(h) for j in range(h) if i!=j):
                    continue
                stats["surviving component/domain cases"]+=1
                def gen(G,first):
                    if len(G)==n:
                        if any(not (a & ~(b | 1<<j)) for i,a in enumerate(G)
                               for j,b in enumerate(G) if i!=j):
                            return
                        if len(list(components(G,(1<<n)-1)))==1:
                            record(G,stats)
                        return
                    t=len(G)-h-1
                    for j in range(first,len(ms)):
                        m=ms[j]
                        if any(G[i].bit_count()>=d for i in bits(m)):
                            continue
                        for b in range(1<<t):
                            if 1+m.bit_count()+b.bit_count()>d:
                                continue
                            z=b<<(h+1)
                            if any(G[i].bit_count()>=d for i in bits(z)):
                                continue
                            A=ext(G,m|1<<root|z)
                            if not has_p6(A):
                                gen(A,j)
                gen(Kroot,0)
        if not complete:
            break
    print("Independent direct enumeration, core order",n,"exhausted",complete,
          "counts",dict(stats),flush=True)
    if not complete:
        break
```
