```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

# Close the m<=12 component inventory from turns 1-3. Discard disconnected
# "kernels" explicitly. For each actual access type s, test its obligatory
# nonadjacent partner t in N(v): this is the ordered witness for (v,x_s).
# Test both cops roaming on all of R+x_s+x_t+v, while a third parks at v.
raw = """
162 261 522 148 296 529 896 73 82 100
18 5 10 20 9 1344 1568 1792 672 448 224
18 5 10 20 9 832 3104 3840 2720 1440 2752 1472
18 5 10 20 9 832 3104 3840 2720 1440 704 448
18 5 10 20 9 2880 3104 3840 2720 1440 704 480
18 5 10 20 9 832 3104 3840 2208 1184 2752 1472
18 5 10 20 9 832 3104 3840 2208 1184 704 448
18 5 10 20 9 3392 3616 3840 2720 1472 736 480
18 5 10 20 9 2368 3616 3840 1184 3264 960 736
354 1541 2314 596 1320 2577 3081 3840 149 170 210 228
674 2309 1546 2196 808 3089 3968 1353 1234 85 484 106
674 2309 1546 2196 808 3089 3968 329 1234 85 356 106
674 2309 1546 2196 808 3089 3968 1353 210 85 228 106
674 2309 1546 2196 808 3089 3968 1097 1106 85 484 106
1442 2821 3210 1812 2472 3601 3968 597 91 234 109 118
682 2437 3594 1301 2472 3601 3968 1107 602 357 236 118
690 3333 2698 1332 2441 3593 3968 1109 602 357 234 118
"""
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def ext(A,s):
    return tuple(a | (((s>>i)&1)<<len(A)) for i,a in enumerate(A))+(s,)
def Gof(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a))
    return G
def path(A):
    def dfs(i, forbid, p):
        if len(p)==6:
            return p
        for j in bits(A[i]&~forbid):
            q=dfs(j,forbid|A[i]|(1<<i),p+(j,))
            if q: return q
    for i in range(len(A)):
        q=dfs(i,1<<i,(i,))
        if q: return q
def trap(A,m,k):
    n=len(A)
    full=(1<<m)-1
    N=[a|1<<i for i,a in enumerate(A)]
    nb=[list(bits(s)) for s in N]
    guards=np.array(N,dtype=np.int32)&full
    T=np.full((n,)*k,full,dtype=np.int32)
    for i in range(k):
        shp=[1]*k
        shp[i]=n
        T &= ~guards.reshape(shp)
    def tab(j0,j1):
        a=[0]
        for j in range(j0,j1):
            a += [s | (N[j]&full) for s in a]
        return np.array(a,dtype=np.int32)
    cut=m//2
    lo,hi=tab(0,cut),tab(cut,m)
    while True:
        if not T.all(): return False
        U=lo[T&((1<<cut)-1)] | hi[T>>cut]
        for i in range(k):
            V=np.moveaxis(U,i,0)
            U=np.moveaxis(np.stack([np.bitwise_and.reduce(V[q],axis=0) for q in nb]),0,i)
        U &= T
        if np.array_equal(U,T): return True
        T=U

cores=[]
seen=[]
for idx,line in enumerate(raw.strip().splitlines()):
    A=tuple(map(int,line.split()))
    H=Gof(A)
    assert all(a==sum(1<<j for j in H[i]) for i,a in enumerate(A))
    if not nx.is_connected(H):
        print("DROP disconnected inventory row",idx, sorted(map(len,nx.connected_components(H))))
    elif not any(nx.is_isomorphic(H,J) for J in seen):
        cores.append((idx,A))
        seen.append(H)
print("connected representatives",[(i,len(a)) for i,a in cores],flush=True)

for idx,A in cores:
    m=len(A)
    assert not path(A) and trap(A,m,2)
    if m==10:
        assert nx.is_isomorphic(Gof(A),nx.petersen_graph())
        continue   # All Petersen-containing R through order 12 done on turn 1.
    cap=21-m
    nonzero=[]
    for s in range(1,1<<m):
        if 1+s.bit_count()>cap: continue
        B=ext(A,s)
        if max(map(int.bit_count,B))>cap: continue
        H=ext(B,1<<m)
        if not path(H) and trap(H,m,2): nonzero.append(s)
    types=[0]+nonzero
    rel={}
    for s,t in combinations_with_replacement(types,2):
        for e in (0,1):
            B=ext(ext(A,s),t|(e<<m))
            H=ext(B,(1<<m)|(2<<m))
            if max(map(int.bit_count,H))<=cap and not path(H):
                # If both traces vanish, H is disconnected. Allow that pair
                # conservatively rather than interpret its partial-game trap.
                if (s==t==0) or trap(H,m,2):
                    rel[s,t,e]=rel[t,s,e]=max(map(int.bit_count,H))
    print("CORE",idx,"m",m,"access",nonzero,
          "nonedge partners",{s:[t for t in types if (s,t,0) in rel] for s in nonzero},
          flush=True)
    for d in range(5,cap+1):
        # q is unrestricted except for the order budget and absence of an
        # isolated exterior vertex (which would have no witness against v).
        qs=[q for q in range(cap-d+1) if q!=1]
        grouped=Counter()
        examples={}
        for q in qs:
            ms=[s for s in types if (s or q) and
                1+s.bit_count()<=d and
                all(a.bit_count()+((s>>i)&1)<=d for i,a in enumerate(A))]
            def ok2(s,t,e):
                return rel.get((s,t,e),100)>0 and rel.get((s,t,e),100)<=d
            # Repeated access types are allowed. Vertices of N(v) do not
            # have immutable edges among themselves, so test both choices.
            def visit(prefix,lo,load):
                if len(prefix)==d:
                    if not any(prefix):return
                    if any(not any(j!=i and ok2(s,t,0) for j,t in enumerate(prefix))
                           for i,s in enumerate(prefix)):return
                    # A necessary ordered witness inside R or from N(v).
                    if any(i!=j and not A[i]&~(A[j]|1<<j) and
                           not any((s>>i)&1 and not (s>>j)&1 for s in prefix)
                           for i in range(m) for j in range(m)):return
                    grouped[q]+=1
                    examples.setdefault(q,prefix)
                    return
                for j in range(lo,len(ms)):
                    s=ms[j]
                    if any(not(ok2(t,s,0) or ok2(t,s,1)) for t in prefix):continue
                    if any(load[i]>=d for i in bits(s)):continue
                    visit(prefix+(s,),j,tuple(w+((s>>i)&1) for i,w in enumerate(load)))
            visit((),0,tuple(a.bit_count() for a in A))
        print("DONE trace-multiset branch core",idx,"d",d,
              "(q,count,first)",[(q,grouped[q],examples.get(q)) for q in qs],flush=True)
print("END component/trace audit through m=12; positive multiset counts are OPEN, not completed graphs.")
```
