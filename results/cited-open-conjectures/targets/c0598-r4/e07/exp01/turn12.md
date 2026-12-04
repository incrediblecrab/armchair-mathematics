```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def vectors(p,d):
    V = list(product(range(p),repeat=d))
    def mul(x,y): return tuple((a+b)%p for a,b in zip(x,y))
    def inv(x): return tuple(-a%p for a in x)
    maps = [lambda x: x[1:]+x[:1],
            lambda x: (x[1],x[0])+x[2:],
            lambda x: ((x[0]+x[1])%p,)+x[1:]]
    return V,mul,inv,maps

def cyclic(q):
    from math import gcd
    V = list(range(q))
    return V,lambda i,j:(i+j)%q,lambda i:-i%q,[
        lambda i,a=a:(a*i)%q for a in range(2,q) if gcd(a,q)==1]

def dihedral(q):
    from math import gcd
    V = [(s,i) for s in range(2) for i in range(q)]
    def mul(x,y): return (x[0]^y[0],(x[1]+(-1)**x[0]*y[1])%q)
    def inv(x): return (x[0],(-(-1)**x[0]*x[1])%q)
    maps = [lambda x:(x[0],(x[1]+x[0])%q)]
    maps += [lambda x,a=a:(x[0],a*x[1]%q) for a in range(2,q) if gcd(a,q)==1]
    return V,mul,inv,maps

def anchored(G,A,B):
    n=len(G); N=[m|1<<i for i,m in enumerate(G)]
    Q=((1<<n)-1)&~(A|B)
    ts={Q&~(N[a]|N[b]) for a in bits(A) for b in bits(B)}
    S=[Q&~m for m in N]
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
            for t in ts:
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
    sizes=[(m&t).bit_count() for m in S for t in ts]
    return min(sizes),max(sizes),tuple(hist)

def rooted_bicliques(G):
    # Translations put a vertex of the first side at 0. In the role
    # graph enumerate maximal cliques containing precisely this fixed role.
    n=len(G); F=(1<<n)-1
    H=nx.Graph()
    U=list(range(1,n)); V=[n+j for j in bits(G[0])]
    H.add_nodes_from(U+V)
    H.add_edges_from(combinations(U,2)); H.add_edges_from(combinations(V,2))
    H.add_edges_from((i,n+j) for i in U for j in bits(G[i]&G[0]))
    for c in nx.find_cliques(H):
        A=1|sum(1<<j for j in c if j<n)
        B=sum(1<<(j-n) for j in c if j>=n)
        if B:
            dom=A|B
            for v in bits(A|B): dom|=G[v]
            if dom==F: yield A,B

def free(G,k):
    n=len(G); F=(1<<n)-1
    N=[m|1<<v for v,m in enumerate(G)]
    W=np.full((n,)*k,F,dtype=np.uint64)
    for i in range(k):
        dims=[1]*k; dims[i]=n
        W &= np.array([F^m for m in N],dtype=np.uint64).reshape(dims)
    ix=tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),k)))
    hist=[]
    while True:
        sizes=[int(s).bit_count() for s in W[ix]]
        hist.append((min(sizes),sum(sizes),sum(bool(s) for s in sizes)))
        R=np.zeros_like(W)
        for v,m in enumerate(N):
            R |= ((W>>np.uint64(v))&np.uint64(1))*np.uint64(m)
        for i in range(k):
            R=np.stack([np.bitwise_and.reduce(np.take(R,list(bits(m)),axis=i),axis=i)
                        for m in N],axis=i)
        T=W&R
        if np.array_equal(T,W): return hist
        W=T

def solve(label,spec):
    V,mul,inv,autos=spec
    n=len(V); F=(1<<n)-1; at={v:i for i,v in enumerate(V)}
    classes=sorted({tuple(sorted({at[v],at[inv(v)]})) for v in V[1:]})
    idc={v:i for i,c in enumerate(classes) for v in c}; d=len(classes)
    images={tuple(idc[at[a(V[c[0]])]] for c in classes) for a in autos}
    assert all(len(set(p))==d for p in images)
    tables=[]
    for p in images:
        table=[]
        for off in range(0,d,8):
            arr=[0]*(1<<min(8,d-off))
            for s in range(1,len(arr)):
                arr[s]=arr[s&(s-1)]|1<<p[off+(s&-s).bit_length()-1]
            table.append(arr)
        tables.append(table)
    edges=[[sum(1<<at[mul(x,V[j])] for j in c) for x in V] for c in classes]
    seen=bytearray(1<<d); seen[0]=1
    count=Counter(); weights=Counter(); detail=Counter(); examples={}
    for mask in range(1,1<<d):
        if seen[mask]: continue
        queue=[mask]; seen[mask]=1
        for s in queue:
            for table in tables:
                w=0
                for j,t in enumerate(table): w |= t[(s>>(8*j))&255]
                if not seen[w]: seen[w]=1; queue.append(w)
        weight=len(queue); count['orbits']+=1
        G=[0]*n
        for j in bits(mask):
            for v,m in enumerate(edges[j]): G[v]|=m
        touched=1
        while True:
            u=touched
            for v in bits(touched): u|=G[v]
            if u==touched: break
            touched=u
        if touched!=F: continue
        def p6(v,avail,left):
            z=avail&G[v]
            if left==1: return bool(z)
            nxt=avail&~G[v]
            return any(p6(y,nxt,left-1) for y in bits(z))
        if p6(0,F^1,5): continue
        count['connected P6-free']+=1; weights['connected P6-free']+=weight
        two=1|G[0]
        for j in bits(G[0]): two|=G[j]
        star=None
        if two==F:
            star=anchored(G,1,G[0])
            if star[0]==0:
                cat='winning star'
                detail['star strict rounds',len(star[2])-1]+=1
                count[cat]+=1; weights[cat]+=weight
                continue
        total=0; best=None; win=False
        for A,B in rooted_bicliques(G):
            total+=1
            r=anchored(G,A,B)
            if best is None or r[:2]<best[0][:2]: best=(r,A,B)
            if r[0]==0: win=True; break
        if win: cat='nonstar wins after star loses' if star else 'nonstar wins, no star'
        elif not total: cat='no dominating biclique'
        else: cat='every dominating biclique loses'
        count[cat]+=1; weights[cat]+=weight
        if cat not in examples:
            examples[cat]=(mask,[classes[i] for i in bits(mask)],star,best)
        if cat=='every dominating biclique loses':
            # Verify whether this instance also falls within the earlier
            # dominating-C6 result. Every cycle can be translated through 0.
            def domcycle(p,used):
                if len(p)==6:
                    if not G[p[-1]]&1: return False
                    cover=used
                    for i in p:
                        if (G[i]&used).bit_count()!=2: return False
                        cover|=G[i]
                    return cover==F
                return any(domcycle(p+(w,),used|1<<w) for w in bits(G[p[-1]]&~used)
                           if not G[w]&(used&~((1<<p[-1])|(1 if len(p)==5 else 0))))
            dc=domcycle((0,),1)
            print('RESTRICTED OBSTRUCTION',label,mask,'inverse classes',
                  [classes[i] for i in bits(mask)],'rooted maximal bicliques',total,
                  'best',best,'dominating C6',dc,
                  'unrestricted',[(k,free(G,k)) for k in (2,3)],flush=True)
    print(label,'orbit counts',dict(count),'labeled generator masks',dict(weights),
          'winning-star depths',dict(detail),'other representatives',examples,flush=True)

for label,spec in [('F3^3',vectors(3,3)),('F2^4',vectors(2,4))]:
    solve(label,spec)
for q in (17,19,23,29,31):
    solve('cyclic '+str(q),cyclic(q))
for q in (5,7,9,11):
    solve('dihedral order '+str(2*q),dihedral(q))
```
