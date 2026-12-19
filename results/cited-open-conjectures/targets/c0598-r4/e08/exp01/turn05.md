```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import networkx as nx

def add(A,m):
    n=len(A)
    return tuple(a|(((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def build(ms):
    A=()
    for m in ms:
        A=add(A,m)
    return A

def graph(A):
    G=nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i,a in enumerate(A) for j in range(i) if a>>j&1)
    return G

def sig(A,S):
    return sum(((A[i]>>j)&1)<<b for b,(i,j) in enumerate(combinations(S,2)))

rules={4:defaultdict(set),5:defaultdict(set)}
p6=set()
for k in (4,6):
    for p in permutations(range(k)):
        A=[0]*k
        for i,j in zip(p,p[1:]):
            A[i]|=1<<j
            A[j]|=1<<i
        if k==4:
            rules[4][sig(A,range(4))].add(1<<p[0])
        else:
            rules[5][sig(A,range(5))].add(A[5])
            p6.add(sig(A,range(6)))

def p6count(A):
    return sum(sig(A,S) in p6 for S in combinations(range(len(A)),6))

def legal(A):
    n=len(A)
    bad=np.zeros(1<<n,bool)
    bad[0]=True
    T=bad.reshape((2,)*n)
    for k in (4,5):
        for S in combinations(range(n),k):
            for m in rules[k].get(sig(A,S),()):
                sl=[slice(None)]*n
                for j,i in enumerate(S):
                    sl[n-1-i]=(m>>j)&1
                T[tuple(sl)]=True
    return list(map(int,np.flatnonzero(~bad)))

def two(A,h):
    n=len(A)
    R=(1<<h)-1
    N=np.array([a|(1<<i) for i,a in enumerate(A)],dtype=np.uint32)
    W=R&~(N[:,None]|N[None,:])
    L=[[j for j in range(n) if int(m)>>j&1] for m in N]
    d=max(map(len,L))
    J=np.array([s+[s[0]]*(d-len(s)) for s in L])
    T=np.empty(1<<h,np.uint32)
    T[0]=0
    for i in range(h):
        T[1<<i:2<<i]=T[:1<<i]|(int(N[i])&R)
    trace=[]
    ix=np.triu_indices(n)
    while True:
        sizes=[int(x).bit_count() for x in W[ix]]
        trace.append(sum(sizes))
        D=np.bitwise_and.reduce(T[W][J],axis=1)
        V=W&np.bitwise_and.reduce(D.T[J],axis=1).T
        if np.array_equal(V,W):
            return trace,min(sizes),max(sizes)
        W=V

# Orders <=7 are independently available from the full atlas. For
# orders 8..11 include all expansions of the corner-free representatives.
atlas_stats=Counter()
for G in nx.graph_atlas_g():
    h=len(G)
    if not h or not nx.is_connected(G):
        continue
    A=tuple(sum(1<<j for j in G[i]) for i in range(h))
    if not p6count(A):
        atlas_stats[h]+=1
        assert two(A,h)[1]==0
print("connected P6-free census orders 1..7:",sorted(atlas_stats.items()))

P=build((0,1,2,4,8,17,0,73,82,100))
F=build((0,1,2,4,8,17,0,73,73,82,100))
reps=[(P,graph(P)),(F,graph(F))]
expansions=Counter()
for m in range(1,1<<10):
    if not any((m>>b)&1 and not (m&~(P[b]|(1<<b))) for b in range(10)):
        continue
    expansions["dominated extensions"]+=1
    A=add(P,m)
    if p6count(A):
        continue
    expansions["P6-free"]+=1
    G=graph(A)
    if not any(nx.is_isomorphic(G,F0) for _,F0 in reps):
        reps.append((A,G))
print("one-corner expansions of Petersen:",dict(expansions))
totals=defaultdict(Counter)
for A,G in reps:
    h=len(A)
    base=two(A,h)
    assert base[1]>0 and not p6count(A)
    L=legal(A)
    fail=[]
    rounds=Counter()
    for m in L:
        tr,lo,hi=two(add(A,m),h)
        if lo:
            fail.append((m,tr,lo,hi))
        else:
            rounds[len(tr)-1]+=1
    totals[h].update(cores=1,legal=len(L),failed=len(fail))
    print("CENSUS REP",tuple(a&((1<<i)-1) for i,a in enumerate(A)),
          "base",base,"legal",len(L),"clearance rounds",dict(rounds),"fail",fail,flush=True)
print("complete gateway census totals:",{h:dict(s) for h,s in totals.items()})

# For each nonclearable mask check whether x starts a four-vertex
# induced path going into H, and whether two gateways can coexist.
H=build((0,1,2,4,8,21,41,50,192,283,397,342))
II=build((0,1,2,4,8,17,42,82,100,73,896,1590,1307,1197,9298,5220,3145))
for A,L in [(H,[277,298,708,1106,2185,3616]),
            (II,[1066,1109,14400,51593,86692,107282])]:
    h=len(A)
    print("root core",h)
    for m in L:
        p=next(((a,b,c) for a,b,c in permutations(range(h),3)
                if (m>>a)&1 and not m&((1<<b)|(1<<c)) and
                (A[a]>>b)&1 and (A[b]>>c)&1 and not (A[a]>>c)&1),None)
        print("mask",m,"x-started P4 core tail",p)
    for j,m in enumerate(L):
        row=[]
        for l in L[j:]:
            flags=0
            for edge in (0,1):
                g=add(add(add(A,m),l|(edge<<h)),3<<h)
                # The single-gateway graphs are legal; a new P6 must use both gateways.
                if not any(sig(g,(*S,h,h+1)) in p6 for S in combinations(range(h),4)) and not any(
                    sig(g,(*S,h,h+1,h+2)) in p6 for S in combinations(range(h),3)):
                    flags|=1<<edge
            row.append(flags)
        print("pair legal-edge flags 1=absent,2=present,3=either:",m,row,flush=True)
```
