```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np

start=monotonic()
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def induced(A,S):
    return sum((A[i]>>j&1)<<h for h,(i,j) in enumerate(C(S,2)))

def proj(T,S):
    v=np.zeros(len(T),np.uint8)
    for h,i in enumerate(S): v|=(((T>>i)&1)<<h).astype(np.uint8)
    return v

def paths(k):
    for p in permutations(range(k)):
        if p[0]>p[-1]: continue
        a=[0]*k
        for i,j in zip(p,p[1:]): a[i]|=1<<j; a[j]|=1<<i
        yield a

one=defaultdict(set); two=defaultdict(lambda:defaultdict(set))
for a in paths(6):
    one[induced(a,range(5))].add(a[5]&31)
    two[induced(a,range(4))][a[4]>>5,a[4]&15].add(a[5]&15)
one={h:np.array([j not in w for j in range(32)]) for h,w in one.items()}
p5={induced(a,range(5)) for a in paths(5)}
p4x=defaultdict(set)
for a in paths(5): p4x[induced(a,range(4))].add(a[4]&15)
p4x={h:np.array([i in v for i in range(16)]) for h,v in p4x.items()}

def forbid(A,T,L,sets):
    for S in sets:
        rr=two.get(induced(A,S))
        if not rr: continue
        v=proj(T,S)
        groups=[np.flatnonzero(v==i).tolist() for i in range(16)]
        bb=[pack(v==i) for i in range(16)]
        for (e,i),w in rr.items():
            b=~sum(bb[j] for j in w)
            if b!=-1:
                a=L[e]; cache={}
                for j in groups[i]:
                    z=a[j]; ent=cache.get(id(z))
                    if ent is None: ent=cache[id(z)]=(z,z&b)
                    a[j]=ent[1]

def root():
    A=[(127^(1<<i))|(128<<i) for i in range(7)]+[1<<i for i in range(7)]
    A[7]|=1<<8; A[8]|=1<<7
    T=np.arange(16384,dtype=np.uint32); T=T[(T&127)!=0]
    for S in C(range(14),5):
        d=one.get(induced(A,S))
        if d is not None: T=T[d[proj(T,S)]]
    # The sole interacting pair of private colors is 01.
    def permitted(c):
        return 3 if c in (1,2) else c
    T=np.array([t for t in map(int,T) if (t&127).bit_count()!=1 or not ((t>>7)&~permitted(t&127))],dtype=np.uint32)
    n=len(T); L=[[(1<<n)-1]*n for _ in range(2)]
    forbid(A,T,L,C(range(14),4))
    priv=[pack((T&127)==1<<i) for i in range(7)]
    for i,w in enumerate(priv):
        v=~sum(z for j,z in enumerate(priv) if not permitted(1<<i)&(1<<j))
        for j in bits(w): L[1][j]&=v
    return A,T,L

def extend(G,live,t):
    A,T,L=G; k=len(A); n=len(T); i=np.flatnonzero(T==t).item()
    assert live>>i&1
    js=[]; vs=[]
    for e in (0,1):
        for j in bits(L[e][i]&live):
            js.append(j); vs.append(int(T[j])|(e<<k))
    B=[a|((t>>j&1)<<k) for j,a in enumerate(A)]+[t]
    V=np.array(vs,dtype=np.uint32); ix=np.array(js,dtype=np.intp); F=[]
    for level in L:
        cache={}; f=[]
        for j in js:
            z=level[j]
            if id(z) not in cache:
                raw=np.frombuffer(z.to_bytes((n+7)//8,"little"),dtype=np.uint8)
                cache[id(z)]=pack(np.unpackbits(raw,bitorder="little")[ix])
            f.append(cache[id(z)])
        F.append(f)
    forbid(B,V,F,(s+(k,) for s in C(range(k),3)))
    return B,V,F

def components(A,B):
    while B:
        c=B&-B; f=c
        while f:
            s=0
            for i in bits(f): s|=A[i]
            f=s&B&~c; c|=f
        yield c
        B^=c

def obligations(A,T):
    k=len(A); M=(1<<k)-1; pure={}; cond=set(); path=[]
    for n in (2,3,4,5,6):
        for S in C(range(k),n):
            B=sum(1<<i for i in S); D=B
            for i in S: D|=A[i]
            miss=M&~D
            if n==6:
                if not miss and all(A[i]&B==B^(1<<i) for i in S):
                    pure[pack((T&B)==0)]=("K6",S)
                continue
            if n==2:
                cond.add((pack((T&miss)==miss),pack((T&B)==0),0))
            if n==3 and not miss: pure[pack((T&B)==0)]=("dom3",S)
            if n==4:
                applies=(T&miss)==miss
                for c in components(A,B): applies&=(T&c)!=0
                if applies.any(): cond.add((pack(applies),pack((T&B)==0),0))
                # P5 = these four pins + x. If all pins missing that
                # P5 form a clique, at least one additional vertex
                # must miss the path and be distinct from x.
                d=p4x.get(induced(A,S))
                if d is not None:
                    ax=d[proj(T,S)]
                    for i,j in C(bits(miss),2):
                        if not A[i]>>j&1: ax&=(T&((1<<i)|(1<<j)))!=0
                    if ax.any(): cond.add((pack(ax),pack((T&B)==0),0))
            if n==5:
                if not miss and len(list(components(A,B)))==1:
                    pure[pack((T&B)==0)]=("connected5",S)
                if all(A[i]&B==B^(1<<i) for i in S):
                    cond.add((pack((T&(B|miss))==(B|miss)),pack((T&B)==0),0))
                if induced(A,S) in p5 and not any(not(A[i]>>j&1) for i,j in C(bits(miss),2)):
                    w=pack((T&B)==0)
                    path.append((w,pack(((T&miss)!=miss)&((T&B)==0)),S))
                    pure[w]=("miss-P5",S)
    for v in range(k):
        for j in range(k):
            if v!=j and not A[v]&~(A[j]|1<<j):
                pure[pack(((T&(1<<v))!=0)&((T&(1<<j))==0))]=("fold",v,j)
        cond.add((pack((T&A[v])==A[v]),pack((T&(1<<v))!=0),0))
        miss=M&~(A[v]|1<<v)
        cond.add((pack((T&miss)==0),pack((T&(1<<v))==0),1))
    return pure,cond,path

def game(G,live):
    A,T,L=G; k=len(A); n=len(T); U=live|(((1<<k)-1)<<n)
    cover=[pack((T&(1<<i))!=0)|((A[i]|1<<i)<<n) for i in range(k)]
    adj=[(L[1][i]&live)|(1<<i)|(int(t)<<n) for i,t in enumerate(T)]+cover
    ps=list(CR(range(k),2)); ts=list(CR(range(k),3))
    pid={p:j for j,p in enumerate(ps)}; tid={p:j for j,p in enumerate(ts)}
    step=[list(bits(A[i]|1<<i)) for i in range(k)]
    rows=[U&~(cover[a]|cover[b]|cover[c]) for a,b,c in ts]
    fidx=[[tid[tuple(sorted((x,b,c)))] for x in range(k)] for b,c in ps]
    pidx=[[pid[tuple(sorted((y,z)))] for y in range(k)] for z in range(k)]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for x in rows))
        if 0 in rows: return ("WIN",ts[rows.index(0)]),hist,{}
        @lru_cache(None)
        def reach(mask):
            v=0
            for i in bits(mask):
                v|=adj[i]
                if v&U==U: break
            return v&U
        nxt=[reach(z) for z in rows]
        reach.cache_clear()
        F=[[0]*len(ps) for _ in range(k)]
        for j,idx in enumerate(fidx):
            vals=[nxt[i] for i in idx]
            for a,xs in enumerate(step):
                v=U
                for x in xs:
                    v&=vals[x]
                    if not v: break
                F[a][j]=v
        H=[[0]*k for _ in ps]
        for j,(a,b) in enumerate(ps):
            f=F[a]
            for z in range(k):
                ix=pidx[z]; v=U
                for y in step[b]:
                    v&=f[ix[y]]
                    if not v: break
                H[j][z]=v
        new=[]
        for val,(a,b,c) in zip(rows,ts):
            f=H[pid[a,b]]
            for z in step[c]:
                val&=f[z]
                if not val: break
            new.append(val)
        if new==rows:
            return ("SURVIVES",),hist,{z:("opening",c) for c,z in zip(ts,rows) if not z>>n}
        rows=new

def unsupported(a,w,level):
    if a.bit_count()<=w.bit_count():
        return sum(1<<i for i in bits(a) if not level[i]&w)
    for j in bits(w):
        a&=~level[j]
        if not a: break
    return a

def solve(G):
    A,T,L=G; live=(1<<len(T))-1; pure,cond,path=obligations(A,T)
    co=[a|b for a,b in zip(*L)]
    while True:
        while True:
            old=live
            for w in sorted(pure,key=int.bit_count):
                ws=w&live
                if not ws: return ("NO_WITNESS",pure[w]),live,[],{}
                live&=~unsupported(live&~ws,ws,co)
            for a,w,e in cond: live&=~unsupported(a&live,w&live,L[e])
            for w,alone,S in path:
                ws=w&live
                z=(ws&alone)|(ws&~unsupported(ws,ws,L[0]))
                if not z: return ("NO_MISSED_NONEDGE",S),live,[],{}
                live&=~unsupported(live&~z,z,co)
            if old==live: break
        out,h,ws=game(G,live)
        if out[0]!="SURVIVES": return out,live,h,{}
        done=ws.keys()<=pure.keys()
        pure.update(ws)
        if done: return out,live,h,pure

def split(T,live,pins,pure):
    block=defaultdict(list)
    for i in range(7):
        block[i<2,tuple((t>>i&1,t>>(7+i)&1) for t in pins)].append(i)
    by=defaultdict(list)
    for j in bits(live):
        t=int(T[j])
        key=(t>>14,tuple(tuple(sorted((t>>i&1)+2*(t>>(7+i)&1) for i in g)) for g in block.values()))
        by[key].append(j)
    ix={}
    for js in by.values():
        u=min(int(T[j]) for j in js)
        for j in js: ix[j]=u
    return min(((tuple(sorted({ix[i] for i in bits(w&live)})),(w&live).bit_count(),why)
                for w,why in pure.items()),key=lambda z:(len(z[0]),z[1],z[0]))

G=root()
o,l,h,w=solve(G)
print("sole interacting private color pair 01, seven clique vertices",len(G[1]),l.bit_count(),o,h,flush=True)
jobs=[]; deferred=[]; stats=Counter()
if o[0]=="SURVIVES":
    bs,raw,why=split(G[1],l,(),w)
    print("first split",why,raw,len(bs),bs,flush=True)
    jobs=[((t,),G,l) for t in bs]
while jobs and monotonic()-start<255:
    pins,parent,pl=jobs.pop(0)
    B=extend(parent,pl,pins[-1])
    o,l,h,w=solve(B); stats[len(pins),o[0]]+=1
    print("pins",pins,len(B[1]),l.bit_count(),o,h,flush=True)
    if o[0]=="SURVIVES":
        bs,raw,why=split(B[1],l,pins,w)
        print("mandatory",why,raw,len(bs),bs,flush=True)
        if len(pins)<=3 and len(bs)<=12:
            jobs.extend((pins+(u,),B,l) for u in bs)
        else: deferred.append(pins)
print("totals",dict(stats),"deferred",deferred,"pending",[p for p,_,_ in jobs],flush=True)
```
