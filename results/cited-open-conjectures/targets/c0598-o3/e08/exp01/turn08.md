```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

def local(A,S):
    return sum((A[i]>>j&1)<<h for h,(i,j) in enumerate(C(S,2)))

def proj(T,S):
    y=np.zeros(len(T),np.uint8)
    for h,v in enumerate(S): y|=(((T>>v)&1)<<h).astype(np.uint8)
    return y

one=defaultdict(set); two=defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    a=[0]*6
    for i,j in zip(p,p[1:]): a[i]|=1<<j; a[j]|=1<<i
    one[local(a,range(5))].add(a[5]&31)
    two[local(a,range(4))][a[4]>>5,a[4]&15].add(a[5]&15)
one={h:np.array([i not in v for i in range(32)]) for h,v in one.items()}

def forbid(A,T,L,sets):
    for S in sets:
        rules=two.get(local(A,S))
        if not rules: continue
        x=proj(T,S)
        groups=[np.flatnonzero(x==i).tolist() for i in range(16)]
        bb=[pack(x==i) for i in range(16)]
        for (e,i),bad in rules.items():
            b=~sum(bb[j] for j in bad)
            if b!=-1:
                for j in groups[i]: L[e][j]&=b

def root():
    A=[(63^(1<<i))|(64<<i) for i in range(6)]+[1<<i for i in range(6)]
    T=np.arange(4096,dtype=np.uint32); T=T[(T&63)!=0]
    for S in C(range(12),5):
        d=one.get(local(A,S))
        if d is not None: T=T[d[proj(T,S)]]
    T=np.array([t for t in map(int,T) if (t&63).bit_count()!=1 or not ((t>>6)&~(t&63))],dtype=np.uint32)
    n=len(T); L=[[(1<<n)-1]*n for _ in range(2)]
    forbid(A,T,L,C(range(12),4))
    priv=[pack((T&63)==1<<i) for i in range(6)]
    for i,m in enumerate(priv):
        other=~(sum(priv)^m)
        for j in bits(m): L[1][j]&=other
    return A,T,L

def extend(A,T,L,live,t):
    k=len(A); n=len(T); i=np.flatnonzero(T==t).item()
    assert live>>i&1
    js=[]; vs=[]
    for e in (0,1):
        for j in bits(live & L[e][i]):
            js.append(j); vs.append(int(T[j])|(e<<k))
    B=[a|((t>>v&1)<<k) for v,a in enumerate(A)]+[t]
    V=np.array(vs,dtype=np.uint32); ix=np.array(js,dtype=np.intp)
    F=[]
    for level in L:
        cache={j:pack(np.unpackbits(np.frombuffer(level[j].to_bytes((n+7)//8,"little"),
                                                   dtype=np.uint8),bitorder="little")[ix])
               for j in set(js)}
        F.append([cache[j] for j in js])
    forbid(B,V,F,(S+(k,) for S in C(range(k),3)))
    return B,V,F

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
    k=len(A); M=(1<<k)-1; pure=set(); cond=set()
    for sz in (4,5):
        for S in C(range(k),sz):
            B=sum(1<<i for i in S); D=B
            for i in S: D|=A[i]
            cc=list(comps(A,B)); miss=M&~D
            if sz==5:
                if not miss and len(cc)==1: pure.add(pack((T&B)==0))
            else:
                applies=(T&miss)==miss
                for c in cc: applies&=(T&c)!=0
                if applies.any(): cond.add((pack(applies),pack((T&B)==0),0))
    for v in range(6,k):
        for j in range(k):
            if v!=j and not A[v]&~(A[j]|1<<j):
                pure.add(pack(((T&(1<<v))!=0)&((T&(1<<j))==0)))
        cond.add((pack((T&A[v])==A[v]),pack((T&(1<<v))!=0),0))
    for j in range(k):
        miss=M&~(A[j]|1<<j)
        cond.add((pack((T&miss)==0),pack((T&(1<<j))==0),1))
    return pure,cond

def game(A,T,L,live,r,learn):
    k=len(A); n=len(T); U=live|(((1<<(k-6))-1)<<n)
    cover=[pack((T&(1<<i))!=0)|(((A[i]|1<<i)>>6)<<n) for i in range(k)]
    adj=[(L[1][i]&live)|(1<<i)|((int(t)>>6)<<n) for i,t in enumerate(T)]+cover[6:]
    ps=list(CR(range(k),2)); ids={p:j for j,p in enumerate(ps)}
    moves=[sorted({ids[min(x,y),max(x,y)] for x in bits(A[a]|1<<a) for y in bits(A[b]|1<<b)}) for a,b in ps]
    # The optional strengthening is independent of which private
    # representatives were chosen: the three nonzero-private-trace
    # doubleton orbits in turn 7 were all impossible at active states.
    priv=sum(1<<i for i in range(6,k) if (A[i]&63).bit_count()==1)
    def elig(t):
        d=(t&63).bit_count()
        return d>=2 and not (learn and d==2 and t&priv)
    large=pack(np.array([elig(int(t)) for t in T],bool))
    large|=sum(1<<(n+v-6) for v in range(6,k) if elig(A[v]))
    rows=[[(large if b<6 else U)&U&~(cover[g]|cover[a]|cover[b]) for g in range(6)] for a,b in ps]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for row in rows for x in row))
        for j,row in enumerate(rows):
            if 0 in row: return ("WIN",(row.index(0),*ps[j])),hist,set()
        qrows=[row for row,(_,b) in zip(rows,ps) if b<6]
        if r is not None and not any(m>>(n+r-6)&1 for row in qrows for m in row):
            return "PIN_NOT_ACTIVE",hist,set()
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
            for m in row:
                v&=pre(m)
                if not v: break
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
            ws={m for row in rows for m in row if not m>>n}
            if r is not None:
                for row in qrows:
                    for m in row:
                        z=m&cover[r]
                        if not z>>n: ws.add(z)
            return "SURVIVES",hist,ws
        rows=new

def reduce(A,T,L,r,learn):
    live=(1<<len(T))-1; pure,cond=obligations(A,T)
    co=[a|b for a,b in zip(*L)]
    while True:
        while True:
            old=live
            for w in sorted(pure,key=int.bit_count):
                w&=live
                if not w: return "NO_WITNESS",live,[],set()
                for i in bits(live&~w):
                    if not co[i]&w: live^=1<<i
            for applies,w,e in cond:
                w&=live
                for i in bits(applies&live):
                    if not L[e][i]&w: live^=1<<i
            if live==old: break
        out,h,ws=game(A,T,L,live,r,learn)
        if out!="SURVIVES": return out,live,h,set()
        if ws<=pure: return out,live,h,pure
        pure.update(ws)

def split(T,live,pins,pure):
    blocks=defaultdict(list)
    for i in range(6):
        blocks[tuple((t>>i&1,t>>(6+i)&1) for t in pins)].append(i)
    by=defaultdict(list)
    for j in bits(live):
        t=int(T[j])
        key=(t>>12,tuple(tuple(sorted((t>>i&1)+2*(t>>(6+i)&1) for i in g)) for g in blocks.values()))
        by[key].append(j)
    ix={i:min(int(T[j]) for j in js) for js in by.values() for i in js}
    return min(((tuple(sorted({ix[i] for i in bits(m&live)})),(m&live).bit_count()) for m in pure),
               key=lambda a:(len(a[0]),a[1],a[0]))

start=monotonic()
G=root()
out,live,h,pure=reduce(*G,None,False)
for j,t in enumerate((3,4408,60)):
    G=extend(*G,live,t)
    out,live,h,pure=reduce(*G,12,False)
    print("unstrengthened prefix",(3,4408,60)[:j+1],"types",len(G[1]),
          "live",live.bit_count(),out,h,flush=True)
    if out!="SURVIVES": break
    print("mandatory split",split(G[1],live,(3,4408,60)[:j+1],pure),flush=True)

if out=="SURVIVES":
    pins=(3,4408,60)
    todo=[(pins,G)]
    while todo and monotonic()-start<258:
        p,g=todo.pop(0)
        o,l,h,req=reduce(*g,12,True)
        print("strengthened",p,"types",len(g[1]),"live",l.bit_count(),o,h,flush=True)
        if o=="SURVIVES":
            bs,raw=split(g[1],l,p,req)
            print("mandatory",raw,bs,flush=True)
            if len(p)<5 and 0<len(bs)<=10:
                for t in bs: todo.append((p+(t,),extend(*g,l,t)))
    print("pending",[p for p,g in todo],flush=True)
```
