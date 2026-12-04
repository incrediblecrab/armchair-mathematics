```python
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def model(q, inside, cross):
    h = len(inside)
    block = (1<<q)-1
    G = [((block ^ (1<<j)) << (q*i)) if inside[i] else 0
         for i in range(h) for j in range(q)]
    for (i,k),t in zip(combinations(range(h),2),cross):
        for j in range(q):
            m = ((1<<j) if t&1 else 0) | ((block^(1<<j)) if t&2 else 0)
            G[q*i+j] |= m << (q*k)
            G[q*k+j] |= m << (q*i)
    return G

def connected(G):
    s = 1
    while True:
        t = s
        for v in bits(s): t |= G[v]
        if t==s: return t==(1<<len(G))-1
        s=t

def induced6(G,q):
    # Starting at column zero and introducing fresh columns in order
    # exhausts paths up to simultaneous column permutations.
    n=len(G); full=(1<<n)-1; h=n//q
    pref=[sum(((1<<min(q,d+1))-1)<<(q*i) for i in range(h))
          for d in range(7)]
    def walk(v,allowed,used,left):
        z=G[v]&allowed
        if left==1: return bool(z)
        z &= pref[used]
        nxt=allowed&~G[v]
        for w in bits(z):
            if walk(w,nxt,max(used,1+w%q),left-1): return True
        return False
    return any(walk(v,full^(1<<v),1,5) for v in range(0,n,q))

def anchored(N,A,B):
    n=len(N); Q=((1<<n)-1) ^ (A|B)
    targets={Q&~(N[a]|N[b]) for a in bits(A) for b in bits(B)}
    if 0 in targets: return 0,0,(0,)
    U=[Q&~m for m in N]
    cache={0:0}
    def reach(m):
        if m not in cache:
            cache[m]=reach(m&(m-1))|N[(m&-m).bit_length()-1]
        return cache[m]
    hist=[]
    while True:
        hist.append(sum(m.bit_count() for m in U))
        ok=[]
        for sy in U:
            u=Q
            for t in targets:
                u &= reach(t&sy)
                if not u: break
            ok.append(u)
        T=[]
        for x,s in enumerate(U):
            for y in bits(N[x]):
                s &= ok[y]
                if not s: break
            T.append(s)
        if T==U: break
        U=T
    sizes=[(m&t).bit_count() for m in U for t in targets]
    return min(sizes),max(sizes),tuple(hist)

def maximal(G,N):
    n=len(G); H=nx.Graph()
    for off in (0,n): H.add_edges_from(combinations(range(off,off+n),2))
    H.add_edges_from((i,n+j) for i,m in enumerate(G) for j in bits(m))
    full=(1<<n)-1
    for c in nx.find_cliques(H):
        A=sum(1<<v for v in c if v<n)
        B=sum(1<<(v-n) for v in c if v>=n)
        if not 0<A<B: continue
        d=A|B
        for v in bits(A|B): d|=N[v]
        if d==full: yield A,B

def free(N,k):
    n=len(N); F=(1<<n)-1
    W=np.full((n,)*k,F,dtype=np.uint64)
    for i in range(k):
        dims=[1]*k; dims[i]=n
        W &= np.array([F^s for s in N],dtype=np.uint64).reshape(dims)
    ix=tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),k)))
    h=[]
    while True:
        sizes=[int(s).bit_count() for s in W[ix]]
        h.append((min(sizes),sum(sizes),sum(bool(z) for z in sizes)))
        R=np.zeros_like(W)
        for v,m in enumerate(N):
            R |= ((W>>np.uint64(v))&np.uint64(1))*np.uint64(m)
        for i in range(k):
            R=np.stack([np.bitwise_and.reduce(np.take(R,list(bits(m)),axis=i),axis=i)
                        for m in N],axis=i)
        T=W&R
        if np.array_equal(T,W): return h
        W=T

def patterns(h):
    E=list(combinations(range(h),2)); P=list(permutations(range(h)))
    P=[(p,[E.index(tuple(sorted((p[i],p[j])))) for i,j in E]) for p in P]
    from itertools import product
    for ncl in range(h+1):
        inside=(0,)*(h-ncl)+(1,)*ncl
        group=[inds for p,inds in P if tuple(inside[j] for j in p)==inside]
        for cross in product(range(4),repeat=len(E)):
            if all(tuple(cross[j] for j in inds)>=cross for inds in group):
                yield inside,cross

def search(h,q):
    counts=Counter(); ex={}
    for inside,cross in patterns(h):
        counts['patterns']+=1
        G=model(q,inside,cross)
        if not connected(G) or induced6(G,q): continue
        counts['connected P6-free']+=1
        N=[s|(1<<i) for i,s in enumerate(G)]
        full=(1<<len(G))-1
        stars=[]
        for v in range(0,len(G),q):
            cover=N[v]
            for w in bits(G[v]): cover|=N[w]
            if cover==full:
                stars.append(anchored(N,1<<v,G[v])[:2])
        if stars and any(not lo for lo,hi in stars):
            counts['winning star']+=1
            if any(lo for lo,hi in stars):
                counts['also a losing star']+=1
            continue
        choices=0; best=None; win=False
        for A,B in maximal(G,N):
            choices+=1
            lo,hi,hist=anchored(N,A,B)
            if best is None or lo<best[0]: best=(lo,hi,hist,A,B)
            if lo==0:
                win=True
                break
        cat=('alternative wins after all stars lose' if stars else 'nonstar wins') if win else (
             'no dominating biclique' if not choices else 'ALL BICLIQUES LOSE')
        counts[cat]+=1
        if cat not in ex and choices:
            ex[cat]=(inside,cross,stars,choices,best)
        if cat=='ALL BICLIQUES LOSE' and counts[cat]<=2:
            print('HARD',h,q,inside,cross,'stars',stars,'maximal count',choices,'best',best,
                  'unrestricted',[(k,free(N,k)) for k in (2,3)],flush=True)
    print('layers',h,'columns',q,'counts',dict(counts),'examples',ex,flush=True)

for h,q in ((3,4),(4,4),(4,6)):
    search(h,q)
```
