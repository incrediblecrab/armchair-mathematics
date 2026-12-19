```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def grid(r,s,fr,fc,ir,ic,rc,centers,cc):
    n=r*s; a=n; b=a+r; h=b+s
    G=[0]*(h+len(centers))
    def edge(i,j):
        G[i]|=1<<j
        G[j]|=1<<i
    for i,j in combinations(range(n),2):
        if i//s!=j//s and i%s!=j%s: edge(i,j)
    for i in range(n):
        for j in range(r):
            if (i//s==j)==fr: edge(i,a+j)
        for j in range(s):
            if (i%s==j)==fc: edge(i,b+j)
    if ir:
        for i,j in combinations(range(a,b),2): edge(i,j)
    if ic:
        for i,j in combinations(range(b,h),2): edge(i,j)
    if rc:
        for i in range(a,b):
            for j in range(b,h): edge(i,j)
    for k,t in enumerate(centers):
        for i in range(h):
            if t>>(0 if i<a else 1 if i<b else 2)&1: edge(h+k,i)
    if cc: edge(h,h+1)
    return G,[0,a,b]+list(range(h,len(G)))

def has_path(G,k,starts):
    F=(1<<len(G))-1
    def go(x,avail,left):
        z=G[x]&avail
        if left==1: return bool(z)
        nxt=avail&~G[x]
        return any(go(v,nxt,left-1) for v in bits(z))
    return any(go(x,F^(1<<x),k-1) for x in starts)

def anchored(G,A,B):
    n=len(G); N=[m|1<<v for v,m in enumerate(G)]
    Q=((1<<n)-1)&~(A|B)
    S=[Q&~m for m in N]
    targets={Q&~(N[a]|N[b]) for a in bits(A) for b in bits(B)}
    cache={0:0}
    def reach(m):
        if m not in cache: cache[m]=reach(m&(m-1))|N[(m&-m).bit_length()-1]
        return cache[m]
    hist=[]
    while True:
        hist.append(sum(m.bit_count() for m in S))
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
                s &= ok[y]
                if not s: break
            T.append(s)
        if T==S: break
        S=T
    sizes=[(m&t).bit_count() for m in S for t in targets]
    return min(sizes),max(sizes),hist

def maximal(G):
    n=len(G); H=nx.Graph()
    for off in (0,n): H.add_edges_from(combinations(range(off,n+off),2))
    H.add_edges_from((i,n+j) for i,m in enumerate(G) for j in bits(m))
    for c in nx.find_cliques(H):
        A=sum(1<<v for v in c if v<n)
        B=sum(1<<(v-n) for v in c if v>=n)
        if 0<A<B:
            d=A|B
            for v in bits(A|B): d|=G[v]
            if d==(1<<n)-1: yield A,B

def free(G,k):
    n=len(G); F=(1<<n)-1; N=[m|1<<v for v,m in enumerate(G)]
    W=np.full((n,)*k,F,dtype=np.uint64)
    for i in range(k):
        dims=[1]*k; dims[i]=n
        W &= np.array([F^m for m in N],dtype=np.uint64).reshape(dims)
    ix=tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),k)))
    hist=[]
    while True:
        sizes=[int(s).bit_count() for s in W[ix]]
        hist.append((min(sizes),sum(sizes),sum(bool(z) for z in sizes)))
        R=np.zeros_like(W)
        for v,m in enumerate(N):
            R |= ((W>>np.uint64(v))&np.uint64(1))*np.uint64(m)
        for i in range(k):
            R=np.stack([np.bitwise_and.reduce(np.take(R,list(bits(m)),axis=i),axis=i)
                        for m in N],axis=i)
        T=W&R
        if np.array_equal(T,W): return hist
        W=T

def run(r,s):
    count=Counter(); ex={}; star_examples={}
    centers=[((),0)]+[((i,),0) for i in range(1,8)]
    centers += [(c,e) for c in combinations_with_replacement(range(1,8),2) for e in range(2)]
    for fr,fc,ir,ic,rc in product(range(2),repeat=5):
        # Exclude an entire extension subtree as soon as the base contains P6.
        base,bs=grid(r,s,fr,fc,ir,ic,rc,(),0)
        if has_path(base,6,bs): continue
        count['P6-free centerless parameters']+=1
        for cs,e in centers:
            G,reps=grid(r,s,fr,fc,ir,ic,rc,cs,e)
            if has_path(G,6,reps): continue
            count['connected P6-free parameters']+=1
            stars=[]
            for v in reps:
                d=G[v]|1<<v
                for w in bits(G[v]): d|=G[w]
                if d==(1<<len(G))-1:
                    stars.append((v,anchored(G,1<<v,G[v])))
            wins=sum(not t[0] for _,t in stars)
            losses=sum(bool(t[0]) for _,t in stars)
            if wins:
                cat='winning and losing stars' if losses else 'winning stars only'
                count[cat]+=1
                star_examples.setdefault(cat,(fr,fc,ir,ic,rc,cs,e,stars))
                continue
            choices=0; best=None; winner=False
            for A,B in maximal(G):
                choices+=1
                result=anchored(G,A,B)
                if best is None or result[:2]<best[0][:2]: best=(result,A,B)
                if not result[0]: winner=True; break
            if winner: cat='nonstar wins after all stars lose' if losses else 'nonstar wins without star'
            else: cat='ALL BICLIQUES LOSE' if choices else 'no dominating biclique'
            count[cat]+=1
            cfg=(r,s,fr,fc,ir,ic,rc,cs,e)
            ex.setdefault(cat,(cfg,stars,best,choices))
            if cat=='ALL BICLIQUES LOSE' and count[cat]<=2:
                print(cat,cfg,'maximal count',choices,'best',best,
                      'unrestricted',[(k,free(G,k)) for k in (2,3)],flush=True)
    print('grid',r,s,'counts',dict(count),'exceptional outcomes',ex,
          'mixed star example',star_examples.get('winning and losing stars'),flush=True)

for r,s in ((3,3),(3,4),(4,4)):
    run(r,s)
```
