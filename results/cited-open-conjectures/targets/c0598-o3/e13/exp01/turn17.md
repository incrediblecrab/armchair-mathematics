```python
from itertools import combinations
from functools import lru_cache
import networkx as nx
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u

def add(A,m):
    return [a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A)]+[m]

def paths(A):
    def dfs(p,av):
        if len(p)==6:
            if p[0]<p[-1]: yield p
            return
        v=p[-1]
        for w in bits(A[v]&av):
            yield from dfs(p+(w,),av&~A[v]&~(1<<w))
    for v in range(len(A)):
        yield from dfs((v,),((1<<len(A))-1)^(1<<v))

def game(A,k):
    from itertools import combinations_with_replacement
    import numpy as np
    n=len(A)
    N=[m|1<<v for v,m in enumerate(A)]
    @lru_cache(None)
    def dil(m):
        u=0
        for i in bits(m): u|=N[i]
        return u
    rows=np.array(N,dtype=np.uint64)
    V=np.full((n,)*k,np.uint64((1<<n)-1))
    for ax in range(k):
        sh=[1]*k; sh[ax]=n
        V&=~rows.reshape(sh)
    I=tuple(map(np.array,zip(*combinations_with_replacement(range(n),k))))
    hist=[]
    while True:
        hist.append(sum(int(x).bit_count() for x in V[I]))
        vals,inv=np.unique(V,return_inverse=True)
        T=np.array([dil(int(x)) for x in vals],dtype=np.uint64)[inv].reshape(V.shape)
        for ax in range(k):
            M=T.swapaxes(0,ax)
            T=np.stack([np.bitwise_and.reduce(M[list(bits(u))],axis=0)
                        for u in N]).swapaxes(0,ax)
        T&=V
        if np.array_equal(T,V): break
        V=T
    return hist,int(np.count_nonzero(V[I])),len(I[0])

cases=[('empty',[42,64,164,146,137,0],
        [552,616,681,745,809,873,937,1001,1896,1897,2025,2921,3049,3945,4073]),
       ('even',[42,85,242,489,0],
        [169,233,424,425,488,489,681,745,936,937,1000,1001,1513,2025])]
for name,pins,traces in cases:
    A=[(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins: A=add(A,m)
    b=len(A); t=len(traces)
    graph=nx.Graph()
    graph.add_nodes_from(range(t))
    F=WCNF()
    sel=list(range(1,t+1))
    for x in sel: F.append([x],weight=1)
    E={}
    for i,j in combinations(range(t),2):
        e=E[i,j]=t+len(E)+1
        ok=[]
        H=add(A,traces[i])
        for a in (0,1):
            J=add(H,traces[j]|(a<<(b+1)))
            if next(paths(J),None) is None:
                ok.append(a)
            else:
                F.append([-sel[i],-sel[j],(-e if a else e)])
        if ok: graph.add_edge(i,j)
    print(name,"pairwise upper bound on distinct fresh replies coexisting",
          max(map(len,nx.find_cliques(graph))),"/",t,flush=True)
    with RC2(F,solver="g4") as s:
        rounds=0
        while True:
            model={x for x in s.compute() if x>0}
            ids=[i for i in range(t) if sel[i] in model]
            H=A[:]
            for j,i in enumerate(ids):
                m=traces[i]|sum(1<<(b+k) for k,h in enumerate(ids[:j]) if E[h,i] in model)
                H=add(H,m)
            P=list(paths(H))
            if not P: break
            cuts=set()
            for p in P:
                vs=sorted(ids[v-b] for v in p if v>=b)
                clause=[-sel[i] for i in vs]
                for i,j in combinations(vs,2):
                    e=E[i,j]
                    clause.append(-e if e in model else e)
                cuts.add(tuple(clause))
            for cut in cuts: s.add_clause(list(cut))
            rounds+=1
    n=len(H)
    N=[a|1<<v for v,a in enumerate(H)]
    def dil(m):
        u=0
        for i in bits(m): u|=N[i]
        return u
    def cc(r,M):
        C=(1<<r)&M
        while True:
            U=dil(C)&M
            if C==U: return C
            C=U
    full=(1<<n)-1
    K=cc(5,full&~(N[1]|N[2]))
    W=[K&~m for m in N]
    hist=[]
    while True:
        hist.append(sum(m.bit_count() for m in W))
        D=list(map(dil,W)); T=W[:]
        for c in range(n):
            for d in bits(N[c]): T[c]&=D[d]
        if W==T: break
        W=T
    print("exact unrestricted-order induced coexistence maximum (not yet guarded)",
          len(ids),"refinements",rounds,"traces",[traces[i] for i in ids])
    print("tail",[H[i]&((1<<i)-1) for i in range(b,n)],"P6",len(P),
          "connected",cc(0,full)==full,"guarded",hist,"root",bool(W[3]&32),
          "actual 3->4 replies",list(bits(W[4]&N[5])),flush=True)
    if W[3]&32 and cc(0,full)==full:
        print("unrestricted triple history/openings/total",game(H,3),flush=True)
```
