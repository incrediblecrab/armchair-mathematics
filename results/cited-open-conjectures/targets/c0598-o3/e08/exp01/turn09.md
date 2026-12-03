```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import defaultdict, Counter
from functools import lru_cache
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def loc(A,S):
    return sum((A[i]>>j&1)<<h for h,(i,j) in enumerate(C(S,2)))

def pr(T,S):
    v=np.zeros(len(T),np.uint8)
    for h,i in enumerate(S): v|=(((T>>i)&1)<<h).astype(np.uint8)
    return v

one=defaultdict(set); two=defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    a=[0]*6
    for i,j in zip(p,p[1:]): a[i]|=1<<j; a[j]|=1<<i
    one[loc(a,range(5))].add(a[5]&31)
    two[loc(a,range(4))][a[4]>>5,a[4]&15].add(a[5]&15)
one={h:np.array([j not in w for j in range(32)]) for h,w in one.items()}

def onegood(A,T,ss):
    g=np.ones(len(T),bool)
    for S in ss:
        d=one.get(loc(A,S))
        if d is not None: g&=d[pr(T,S)]
    return g

def rules(A,T,L,ss):
    for S in ss:
        rr=two.get(loc(A,S))
        if not rr: continue
        v=pr(T,S)
        groups=[np.flatnonzero(v==j).tolist() for j in range(16)]
        bb=[pack(v==j) for j in range(16)]
        for (e,i),bad in rr.items():
            b=~sum(bb[j] for j in bad)
            if b!=-1:
                for j in groups[i]: L[e][j]&=b

def maskedbits(m,ix,n):
    b=np.frombuffer(m.to_bytes((n+7)//8,"little"),dtype=np.uint8)
    return pack(np.unpackbits(b,bitorder="little")[ix])

def types(A):
    T=np.arange(4096,dtype=np.uint32)
    T=T[onegood(A,T,C(range(12),5))]
    old=sum((int(t)&63)==0 for t in T)
    B=[a|((i<6)<<12) for i,a in enumerate(A)]+[63]
    extra5=[s+(12,) for s in C(range(12),4)]
    U=T|4096
    ok1=onegood(B,U,extra5)
    T=T[((T&63)!=0)|ok1]
    return T,B,old

def tables(A,T,B):
    n=len(T); E=(1<<n)-1; L=[[E]*n for _ in range(2)]
    rules(A,T,L,C(range(12),4))
    # A vertex x missing the six clique pins has an actual neighbor z
    # elsewhere in Q. z sees all six q_i and none of their private pins.
    # Demand a separate consistent z for each end missing the six:
    # these witnesses need not be equal, and may be the other end.
    zeros=np.flatnonzero((T&63)==0).tolist()
    if not zeros: return L
    V=np.concatenate((T,T|4096))
    extra5=[s+(12,) for s in C(range(12),4)]
    ok=onegood(B,V,extra5)
    extn=2*n; M=(1<<extn)-1; Vgood=pack(ok)
    K=[[Vgood]*extn for _ in range(2)]
    rules(B,V,K,(s+(12,) for s in C(range(12),3)))
    ztype=int(np.flatnonzero(T==63)[0])
    for e in range(2):
        for i in zeros:
            row=K[e][n+i]
            supported=(row&E)|(row>>n)
            if e: supported|=1<<ztype  # y might be z itself
            bad=L[e][i]&~supported
            L[e][i]&=supported
            for j in bits(bad): L[e][j]&=~(1<<i)
    return L

def comps(A,M):
    while M:
        c=M&-M; f=c
        while f:
            s=0
            for i in bits(f): s|=A[i]
            f=s&M&~c; c|=f
        yield c
        M^=c

def obligations(A,T):
    k=len(A); M=(1<<k)-1; pure={}; cond=set()
    for sz in (4,5):
        for S in C(range(k),sz):
            B=sum(1<<i for i in S); D=B
            for i in S: D|=A[i]
            cc=list(comps(A,B)); miss=M&~D
            if sz==5:
                if not miss and len(cc)==1:
                    pure.setdefault(pack((T&B)==0),("connected5",S))
            else:
                applies=(T&miss)==miss
                for c in cc: applies&=(T&c)!=0
                if applies.any(): cond.add((pack(applies),pack((T&B)==0),0))
    # In a minimum counterexample in the whole dominating-clique class,
    # only a vertex outside the full Q is guaranteed deletable.
    for v in range(6,k):
        for j in range(k):
            if v!=j and not A[v]&~(A[j]|1<<j):
                pure.setdefault(pack(((T&(1<<v))!=0)&((T&(1<<j))==0)),("fold",v,j))
        cond.add((pack((T&A[v])==A[v]),pack((T&(1<<v))!=0),0))
    for j in range(k):
        miss=M&~(A[j]|1<<j)
        cond.add((pack(((T&miss)==0)&(T!=63)),pack((T&(1<<j))==0),1))
    return pure,cond

def game(A,T,L,live):
    n=len(T); U=live|(63<<n)
    cover=[pack((T&(1<<i))!=0)|(((A[i]|1<<i)>>6)<<n) for i in range(12)]
    adj=[(L[1][i]&live)|(1<<i)|((int(t)>>6)<<n) for i,t in enumerate(T)]+cover[6:]
    ps=list(CR(range(12),2)); ids={p:j for j,p in enumerate(ps)}
    moves=[sorted({ids[min(x,y),max(x,y)] for x in bits(A[a]|1<<a) for y in bits(A[b]|1<<b)}) for a,b in ps]
    rows=[[U&~(cover[g]|cover[a]|cover[b]) for g in range(6)] for a,b in ps]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for row in rows for x in row))
        for j,row in enumerate(rows):
            if 0 in row: return (row.index(0),*ps[j]),hist,{}
        @lru_cache(None)
        def pre(m):
            v=0
            for i in bits(m):
                v|=adj[i]
                if v&U==U: break
            return v
        common=[]
        for row in rows:
            v=U
            for m in row: v&=pre(m)
            common.append(v)
        pre.cache_clear()
        new=[]
        for row,op in zip(rows,moves):
            v=U
            for j in op:
                v&=common[j]
                if not v: break
            new.append([x&v for x in row])
        if new==rows:
            return None,hist,{m:("opening",g,*ps[j]) for j,row in enumerate(rows) for g,m in enumerate(row) if not m>>n}
        rows=new

def reduce(A,T,B):
    pure,cond=obligations(A,T)
    if 0 in pure: return pure[0],len(T),[],0
    L=tables(A,T,B)
    live=(1<<len(T))-1; co=[a|b for a,b in zip(*L)]
    while True:
        while True:
            old=live
            for w in sorted(pure,key=int.bit_count):
                ws=w&live
                if not ws: return pure[w],live.bit_count(),[],0
                for i in bits(live&~ws):
                    if not (co[i]&ws): live^=1<<i
            for applies,w,e in cond:
                w&=live
                for i in bits(applies&live):
                    if not (L[e][i]&w): live^=1<<i
            if live==old: break
        op,h,ws=game(A,T,L,live)
        if op is not None: return ("win",op),live.bit_count(),h,0
        if ws.keys()<=pure.keys():
            return ("survives",),live.bit_count(),h,(live&pack((T&63)==0)).bit_count()
        pure.update(ws)

count=Counter()
for aid,g in enumerate(nx.graph_atlas_g()):
    if len(g)!=6: continue
    P=[sum(1<<j for j in g[i]) for i in range(6)]
    for S in C(range(6),4):
        m=sum(1<<i for i in S)
        if sorted((P[i]&m).bit_count() for i in S) in ([1,1,2,2],[1,1,1,1],[0,1,1,2]): break
    else:
        A=[(63^(1<<i))|(64<<i) for i in range(6)]+[(1<<i)|(p<<6) for i,p in enumerate(P)]
        T,B,old=types(A)
        out,n,h,remaining=reduce(A,T,B)
        print(aid,"zero Q types before/after extra neighbor",old,int(np.count_nonzero((T&63)==0)),
              "result",out,"live",n,"game",h,"surviving empty types",remaining,flush=True)
        count[out[0]]+=1
print("arbitrary clique size, six pinned pairs:",dict(count))
```
