```python
from itertools import permutations, combinations
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def crown(q):
    n=3*q+1
    E=set()
    for i in range(q):
        E.update((i,q+j) for j in range(q) if i!=j)
        E.update(((i,2*q+i),(q+i,2*q+i),(2*q+i,3*q)))
        E.update((2*q+i,2*q+j) for j in range(i+1,q))
    return tuple(sum(1<<(b if a==v else a) for a,b in E if v in (a,b)) for v in range(n))

def add(G,m):
    b=1<<len(G)
    return tuple(x|(b if m>>i&1 else 0) for i,x in enumerate(G))+(m,)

def paths(G,k):
    n=len(G); f=(1<<n)-1
    def go(p,avail):
        v=p[-1]
        if len(p)==k:
            if p[0]<v: yield p
        else:
            for w in bits(G[v]&avail): yield from go(p+(w,),avail&~G[v])
    for v in range(n): yield from go((v,),f^(1<<v))

def extension_filter(G):
    # For a new vertex z in a P6, deleting z leaves P5, P4+P1 or P3+P2.
    # Record exactly the allowed-to-be-bad neighborhoods on each such 5-set.
    F=(1<<len(G))-1
    bad={}
    def rule(t,m):
        bad.setdefault(t,set()).add(m)
    for p in paths(G,5):
        t=sum(1<<v for v in p)
        for v in (p[0],p[-1]): rule(t,1<<v)
    for k in (3,4):
        for p in paths(G,k):
            t=sum(1<<v for v in p)
            rem=F^t
            for v in p: rem&=~G[v]
            for w in bits(rem):
                if k==4:
                    for e in (p[0],p[-1]): rule(t|1<<w,1<<e|1<<w)
                else:
                    for u in bits(rem&G[w]):
                        for e in (p[0],p[-1]): rule(t|1<<w|1<<u,1<<e|1<<w)
    return sorted(bad.items(),key=lambda z:-len(z[1]))

def anchored(G,A,B):
    n=len(G); N=[x|1<<i for i,x in enumerate(G)]
    Q=((1<<n)-1) ^ (A|B)
    targets={Q&~(N[a]|N[b]) for a in bits(A) for b in bits(B)}
    if 0 in targets: return 0,0
    S=[Q&~m for m in N]
    memo={0:0}
    def reach(m):
        if m not in memo: memo[m]=reach(m&(m-1))|N[(m&-m).bit_length()-1]
        return memo[m]
    while True:
        ok=[]
        for sy in S:
            u=Q
            for t in targets:
                u &= reach(t&sy)
                if not u: break
            ok.append(u)
        T=[]
        for x,s in enumerate(S):
            for y in bits(N[x]):
                s&=ok[y]
                if not s: break
            T.append(s)
        if T==S: break
        S=T
    sizes=[(m&t).bit_count() for m in S for t in targets]
    return min(sizes),max(sizes)

def maximal(G):
    n=len(G); H=nx.Graph()
    for off in (0,n): H.add_edges_from(combinations(range(off,off+n),2))
    H.add_edges_from((i,n+j) for i,m in enumerate(G) for j in bits(m))
    full=(1<<n)-1
    for c in nx.find_cliques(H):
        A=sum(1<<v for v in c if v<n)
        B=sum(1<<(v-n) for v in c if v>=n)
        if not 0<A<B: continue
        d=A|B
        for v in bits(d): d|=G[v]
        if d==full: yield A,B

def types(q):
    # One column is encoded by its three incidence bits. Sort columns;
    # then quotient by the global swap of the two independent layers.
    from itertools import combinations_with_replacement
    for cs in combinations_with_replacement(range(8),q):
        if tuple(sorted((z&4)|((z&1)<<1)|((z&2)>>1) for z in cs))<cs: continue
        m=sum(1<<(i*q+j) for i in range(3) for j,z in enumerate(cs) if z>>i&1)
        for h in range(2):
            z=m|(h<<(3*q))
            if z: yield z

def run(q):
    G=crown(q); Z=((1<<q)-1)<<(2*q); h=1<<(3*q)
    bad=extension_filter(G)
    counts=Counter(); priv=[]; hist=Counter(); best=None; failed=[]
    for m in types(q):
        counts['nonisolated extension orbits']+=1
        if any(m&t in vals for t,vals in bad): continue
        counts['P6-free']+=1
        H=add(G,m)
        if not m&Z and m&h: priv.append((m&((1<<(2*q))-1),))
        if not m&(Z|h): continue
        counts['old star dominates']+=1
        lo,hi=anchored(H,h,Z)
        if not hi: continue
        counts['old star has survivor']+=1
        outs=Counter()
        for A,B in maximal(H):
            a,b=anchored(H,A,B)
            outs['lose' if a else ('mixed' if b else 'win')]+=1
        good=outs['win']+outs['mixed']
        hist[(bool(lo),good==0)]+=1
        if not good: failed.append(m)
        if best is None or good<best[0]: best=good,m,dict(outs),(lo,hi)
    print('q',q,'counts',dict(counts),'old star wholly losing vs no alternative',dict(hist),
          'fewest winning alternatives',best,'hard masks',failed[:10],flush=True)
    print('all h-private extension masks on L,R up to symmetry',
          [z[0] for z in priv],flush=True)
    if failed:
        from itertools import combinations_with_replacement
        import numpy as np
        for m in failed[:1]:
            H=add(G,m); n=len(H); F=(1<<n)-1; N=[x|1<<i for i,x in enumerate(H)]
            print('candidate mask',m,'P5,P6',sum(1 for _ in paths(H,5)),sum(1 for _ in paths(H,6)))
            for k in (2,3):
                W=np.full((n,)*k,F,dtype=np.uint64)
                for i in range(k):
                    dims=[1]*k; dims[i]=n
                    W &= np.array([F^s for s in N],dtype=np.uint64).reshape(dims)
                ix=tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),k)))
                hist=[]
                while True:
                    sizes=[int(s).bit_count() for s in W[ix]]
                    hist.append((min(sizes),sum(sizes)))
                    R=np.zeros_like(W)
                    for v,t in enumerate(N):
                        R|=((W>>np.uint64(v))&np.uint64(1))*np.uint64(t)
                    for i in range(k):
                        R=np.stack([np.bitwise_and.reduce(np.take(R,list(bits(t)),axis=i),axis=i)
                                    for t in N],axis=i)
                    T=W&R
                    if np.array_equal(T,W): break
                    W=T
                print('unrestricted',k,hist,flush=True)
for q in (4,5):
    run(q)
```
