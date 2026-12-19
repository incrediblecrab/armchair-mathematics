```python
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np

# Replay the only positive trace-multiset branches through |R|=12.
cores = {
    14: (1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118),
    15: (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
}

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def add(A,s):
    return tuple(a | (((s>>i)&1)<<len(A)) for i,a in enumerate(A))+(s,)

def paths(A,h,start=None):
    def dfs(i,p,forbid):
        if len(p)==h:
            yield p
        else:
            for j in bits(A[i]&~forbid):
                yield from dfs(j,p+(j,),forbid|A[i]|1<<i)
    for i in range(len(A)) if start is None else [start]:
        yield from dfs(i,(i,),1<<i)

def tough(A,m):
    n=len(A)
    F=(1<<m)-1
    N=[a|1<<i for i,a in enumerate(A)]
    nb=[list(bits(s)) for s in N]
    g=np.array(N,dtype=np.int32)&F
    T=F&~(g[:,None]|g[None,:])
    def tab(js):
        t=[0]
        for j in js: t += [a | (N[j]&F) for a in t]
        return np.array(t,dtype=np.int32)
    k=m//2
    lo,hi=tab(range(k)),tab(range(k,m))
    while T.all():
        U=lo[T&((1<<k)-1)] | hi[T>>k]
        V=np.stack([np.bitwise_and.reduce(U[q],axis=0) for q in nb])
        V=T & np.stack([np.bitwise_and.reduce(V[:,q],axis=1) for q in nb]).T
        if np.array_equal(T,V): return True
        T=V
    return False

def coreaudit(idx,A):
    m=len(A); d=7; q=2
    types=[0]
    p4={}
    for s in range(1,1<<m):
        if s.bit_count()+1>d: continue
        B=add(A,s)
        H=add(B,1<<m)
        if max(map(int.bit_count,H))>d or next(paths(H,6),None): continue
        if tough(H,m):
            types.append(s)
            p4[s]=next(paths(B,4,m))
    print("ACCESS",idx, "trace:induced P4 from x into R",p4,flush=True)
    rel={}
    for s,t in combinations_with_replacement(types,2):
        for e in (0,1):
            H=add(add(add(A,s),t|(e<<m)),3<<m)
            if max(map(int.bit_count,H))<=d and not next(paths(H,6),None):
                if not(s or t) or tough(H,m):
                    rel[s,t,e]=rel[t,s,e]=True
    count=Counter()
    for M in combinations_with_replacement(types,d):
        if not any(M): continue
        if any(a.bit_count()+sum(s>>i&1 for s in M)>d for i,a in enumerate(A)):continue
        if any(not (rel.get((s,t,0)) or rel.get((s,t,1)))
               for i,s in enumerate(M) for t in M[i+1:]): continue
        if any(not any(j!=i and rel.get((s,t,0)) for j,t in enumerate(M))
               for i,s in enumerate(M)):continue
        if any(i!=j and not A[i]&~(A[j]|1<<j) and
               not any((s>>i)&1 and not (s>>j)&1 for s in M)
               for i in range(m) for j in range(m)):continue
        count["pair-compatible"]+=1
        z=M.count(0)
        assert z>0
        # The two other exterior vertices u,w must be adjacent: otherwise
        # (u,v) has no third-vertex witness. Each zero-trace neighbor y
        # needs a witness for (y,v), necessarily u or w. Thus {v}, all
        # zero-trace neighbors and {u,w} induce a connected set W. W is
        # anticomplete to R. Every positive x is adjacent to v in W.
        #
        # A mixed neighborhood of x on W gives an edge ij of W with
        # i adjacent to x, j not. Then j-i-x followed by the last three
        # vertices of the certified P4 is induced P6. Consequently x is
        # complete to W; this gives an exact per-branch degree certificate.
        s=max(M,key=int.bit_count)
        forced=1+z+q+s.bit_count()
        assert forced>d
        count["degree-excluded"]+=1
        print("EXCLUDE",idx,"M",M,"positive",s,"P4",p4[s],
              "forced_degree",forced,">",d,flush=True)
    print("DONE",idx,"m,d,q",(m,d,q),dict(count),flush=True)
    return count["degree-excluded"]

assert [coreaudit(i,A) for i,A in cores.items()]==[7,9]
print("END all 16 previously open |R|=12 branches excluded; no full-game survivors.")
```
