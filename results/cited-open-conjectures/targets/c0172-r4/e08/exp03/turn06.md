```python
from collections import Counter
from itertools import combinations
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

# Resolve the partial profiles as a function of the actual protected set S,
# including distinct S that induce the same marking. Also distinguish a
# lost orbit forced by the marks alone from one needing a neighborhood test.
runs = [
    (b"M|eKMD_OXDF@Bb?}?",25,[
        (0,(2,1,7,6),0),(2,(10,8,1,0),0),(6,(0,7,13,10),0),
        (10,(2,11,12,6),0),(10,(6,13,8,2),0)]),
    (b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G",55,[
        (0,(9,8,7,6),1),(9,(12,16,8,0),2),(9,(16,8,0,10),0),
        (16,(6,17,8,9),2),(16,(17,8,9,12),0),
        (16,(8,9,12,15),0),(16,(9,12,15,6),1)]),
    (b"QhfBKWFAWD`B?bA@b?GCFK_Nw??",16,[])]
patterns = [(0,1,0,1),(0,1,0,2),(0,1,2,1)]

def packed(z):
    return int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")

def expand(b,n):
    return np.unpackbits(np.frombuffer(b.to_bytes((n+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:n].astype(bool)

for code,npath,exceptions in runs:
    G=nx.from_graph6_bytes(code)
    _,emb=nx.check_planarity(G)
    seen=set()
    faces=[tuple(emb.traverse_face(u,v,seen)) for u in G for v in emb[u] if (u,v) not in seen]
    hist=Counter({7:npath*(1<<(len(G)-1))})
    for h,path,k in exceptions:
        V=sorted(set(G)-{h})
        n=len(V)
        F=[sum(1<<V.index(v) for v in f) for f in faces if h not in f]
        S=np.arange(1<<n,dtype=np.uint32)
        T=np.zeros_like(S)
        for f in F:T[(S&f)==0] |= f
        ts,inv=np.unique(T,return_inverse=True)
        ts=ts.astype(np.uint32)
        nt=len(ts)
        allT=(1<<nt)-1
        N=[[V.index(w) for w in G[v] if w!=h] for v in V]
        def x(v,j):return 1+4*v+j
        def name(z):return tuple(v for i,v in enumerate(V) if (int(z)>>i)&1)
        p=[V.index(v) for v in path]
        pins=[x(v,j) for v,j in zip(p,patterns[k])]
        with Minisat22() as sat:
            for v in range(n):
                sat.add_clause([x(v,i) for i in range(4)])
                for i,j in combinations(range(4),2):sat.add_clause([-x(v,i),-x(v,j)])
            acts={}; edges={}; checks={}
            for u,v in combinations(range(n),2):
                m=(1<<u)|(1<<v)
                inc=[f for f in F if (f&m)==m]
                if not inc:continue
                g=4*n+len(acts)+1
                acts[g]=packed(np.logical_or.reduce([(ts&f)==f for f in inc]))
                edges[g]=(u,v)
                for i in range(4):sat.add_clause([-g,-x(u,i),-x(v,i)])
            for v in sorted(set(range(n))-set(p)):
                g=4*n+len(acts)+1
                acts[g]=packed((ts&(1<<v))==0); checks[g]=v
                for bad in combinations(range(4),min(3,len(N[v]))-1):
                    sat.add_clause([-g]+[x(w,i) for w in N[v] for i in range(4) if i not in bad])
            def losses(use_checks):
                todo=allT;neg=0
                while todo:
                    i=todo.bit_length()-1
                    aa=pins+[g for g,a in acts.items() if (use_checks or g in edges) and ((a>>i)&1)]
                    stamp=allT
                    if sat.solve(assumptions=aa):
                        model=set(sat.get_model())
                        c=[next(i for i in range(4) if x(v,i) in model) for v in range(n)]
                        for g,(u,v) in edges.items():
                            if c[u]==c[v]:stamp &= ~acts[g]
                        if use_checks:
                            for g,v in checks.items():
                                if len({c[w] for w in N[v]})<min(3,len(N[v])):stamp &= ~acts[g]
                    else:
                        for g in sat.get_core():
                            if g in acts:stamp &= acts[g]
                        neg |= stamp
                    assert (stamp>>i)&1
                    todo &= ~stamp
                return expand(neg,nt)[inv]
            full=losses(True)
            weak=losses(False)
        assert not np.any(weak&~full)
        nloss=int(full.sum())
        hist[7]-=nloss;hist[7^(1<<k)]+=nloss
        # If loss is downward closed in S, its maximal losing sets or the
        # minimal winning sets reconstruct the precise answer for EVERY S.
        maxfail=full.copy();minwin=~full
        monotone=True
        for i in range(n):
            upper=S|(1<<i);lower=S&~np.uint32(1<<i)
            monotone &= not np.any(full[upper]&~full)
            maxfail &= ((S>>i&1)!=0)|~full[upper]
            minwin &= ((S>>i&1)==0)|full[lower]
        boundary=[]
        if monotone:
            A=np.flatnonzero(maxfail);B=np.flatnonzero(minwin)
            typ,ids=("max losing",A) if len(A)<len(B) else ("min winning",B)
            boundary=[typ,len(ids)]
            if len(ids)<=20:boundary.append([name(z) for z in ids])
        print("h/path/lost",h,path,patterns[k],"S losing",nloss,"marks alone",int(weak.sum()),
              "downward closed",monotone,boundary,flush=True)
    print("ALL protected S histogram",code.decode(),dict(sorted(hist.items())),flush=True)
```
