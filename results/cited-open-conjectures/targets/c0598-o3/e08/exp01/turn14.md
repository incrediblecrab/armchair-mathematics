```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np

start=monotonic()
m=7; Q=127
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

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

def forbid(A,T,L,sets):
    for S in sets:
        rr=two.get(loc(A,S))
        if not rr: continue
        x=pr(T,S); group=[np.flatnonzero(x==i).tolist() for i in range(16)]
        bb=[pack(x==i) for i in range(16)]
        for (e,i),bad in rr.items():
            b=~sum(bb[j] for j in bad)
            if b!=-1:
                a=L[e]; cache={}
                for j in group[i]:
                    z=a[j]; ent=cache.get(id(z))
                    if ent is None: ent=cache[id(z)]=(z,z&b)
                    a[j]=ent[1]

def root():
    A=[(Q^(1<<i))|(1<<(7+i)) for i in range(7)]+[1<<i for i in range(7)]
    T=np.arange(16384,dtype=np.uint32); T=T[(T&Q)!=0]
    for S in C(range(14),5):
        d=one.get(loc(A,S))
        if d is not None: T=T[d[pr(T,S)]]
    T=np.array([t for t in map(int,T) if (t&Q).bit_count()!=1 or not ((t>>7)&~(t&Q))],dtype=np.uint32)
    n=len(T); L=[[(1<<n)-1]*n for _ in range(2)]
    forbid(A,T,L,C(range(14),4))
    priv=[pack((T&Q)==1<<i) for i in range(7)]
    for w in priv:
        v=~(sum(priv)^w)
        for j in bits(w): L[1][j]&=v
    return A,T,L

def extend(G,live,t,maxrep):
    A,T,L=G; k=len(A); n=len(T); i=np.flatnonzero(T==t).item()
    assert live>>i&1
    js=[]; vs=[]
    for e in (0,1):
        for j in bits(L[e][i]&live):
            u=int(T[j])
            if maxrep and e and (u&Q).bit_count()==1 and not ((t>>7)&(u&Q)): continue
            js.append(j); vs.append(u|(e<<k))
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
                    pure.setdefault(pack((T&B)==0),("connected5",))
            else:
                applies=(T&miss)==miss
                for c in cc: applies&=(T&c)!=0
                if applies.any(): cond.add((pack(applies),pack((T&B)==0),0))
    for v in range(k):
        for j in range(k):
            if v!=j and not A[v]&~(A[j]|1<<j):
                pure.setdefault(pack(((T&(1<<v))!=0)&((T&(1<<j))==0)),("fold",))
        cond.add((pack((T&A[v])==A[v]),pack((T&(1<<v))!=0),0))
        miss=M&~(A[v]|1<<v)
        cond.add((pack((T&miss)==0),pack((T&(1<<v))==0),1))
    return pure,cond

def game(G,live,cap,activepins):
    A,T,L=G; k=len(A); n=len(T); U=live|(((1<<(k-7))-1)<<n)
    cover=[pack((T&(1<<i))!=0)|(((A[i]|1<<i)>>7)<<n) for i in range(k)]
    adj=[(L[1][i]&live)|(1<<i)|((int(t)>>7)<<n) for i,t in enumerate(T)]+cover[7:]
    ps=list(CR(range(k),2)); ids={p:j for j,p in enumerate(ps)}
    moves=[sorted({ids[min(x,y),max(x,y)] for x in bits(A[a]|1<<a) for y in bits(A[b]|1<<b)}) for a,b in ps]
    # Active size-four vertices see private vertices in zero colors,
    # one color, or exactly the three colors outside their Q-trace
    # (turn 13, using maximally adjacent representatives). For the
    # current pins we see only a SUBSET of that true private support.
    priv=[(1<<v,A[v]&Q) for v in range(7,k) if (A[v]&Q).bit_count()==1]
    def eligible(t):
        B=t&Q
        if B.bit_count()!=4: return B.bit_count()>4
        P=0
        for bit,col in priv:
            if t&bit: P|=col
        return P.bit_count()<=cap and (P.bit_count()<=1 or not (P&B))
    large=pack(np.array([eligible(int(t)) for t in T],bool))
    large|=sum(1<<(n+v-7) for v in range(7,k) if eligible(A[v]))
    rows=[[(large if b<7 else U)&U&~(cover[g]|cover[a]|cover[b]) for g in range(7)] for a,b in ps]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for row in rows for x in row))
        for j,row in enumerate(rows):
            if 0 in row: return ("WIN",row.index(0),*ps[j]),hist,{}
        qr=[(a,b,g,rows[j][g]) for j,(a,b) in enumerate(ps) if b<7 for g in range(7)]
        for r in activepins:
            if not any(z>>(n+r-7)&1 for a,b,g,z in qr):
                return ("NOT_ACTIVE",r),hist,{}
        @lru_cache(None)
        def pre(z):
            v=0
            for i in bits(z):
                v|=adj[i]
                if v&U==U: break
            return v
        common=[]
        for row in rows:
            v=U
            for z in row:
                v&=pre(z)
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
            ws={z:("opening",) for row in rows for z in row if not z>>n}
            for a,b,g,z in qr:
                if not z>>n: ws[z]=("active",)
                for r in activepins:
                    w=z&cover[r]
                    if not w>>n: ws[w]=("active",)
            return ("SURVIVES",),hist,ws
        rows=new

def prune(a,w,level):
    if a.bit_count()<=w.bit_count():
        return sum(1<<i for i in bits(a) if not level[i]&w)
    for j in bits(w):
        a&=~level[j]
        if not a: break
    return a

def solve(G,cap,activepins):
    A,T,L=G; live=(1<<len(T))-1; pure,cond=obligations(A,T)
    co=[a|b for a,b in zip(*L)]
    while True:
        while True:
            old=live
            for w in sorted(pure,key=int.bit_count):
                ws=w&live
                if not ws: return ("NO_WITNESS",pure[w]),live,[],{}
                live&=~prune(live&~ws,ws,co)
            for a,w,e in cond: live&=~prune(a&live,w&live,L[e])
            if live==old: break
        out,h,ws=game(G,live,cap,activepins)
        if out[0]!="SURVIVES": return out,live,h,{}
        complete=ws.keys()<=pure.keys()
        pure.update(ws)
        if complete: return out,live,h,pure

def split(T,live,pins,pure):
    blocks=defaultdict(list)
    for i in range(7): blocks[tuple((t>>i&1,t>>(7+i)&1) for t in pins)].append(i)
    by=defaultdict(list)
    for j in bits(live):
        t=int(T[j])
        key=(t>>14,tuple(tuple(sorted((t>>i&1)+2*(t>>(7+i)&1) for i in g)) for g in blocks.values()))
        by[key].append(j)
    ix={}
    for js in by.values():
        u=min(int(T[j]) for j in js)
        for j in js: ix[j]=u
    return min(((tuple(sorted({ix[i] for i in bits(w&live)})),(w&live).bit_count(),why)
                for w,why in pure.items()),key=lambda z:(len(z[0]),z[2]!=("active",),z[1],z[0]))

# Choose an active four-trace with largest actual private support.
# Each later pin required as an all-Q reply is itself certified active,
# even when the chosen canonical representative permutes an opening.
R=root(); stats=Counter(); deferred=[]
jobs=[]
for cap,roots in [(0,[15]),(1,[143,158]),(3,[1016])]:
    o,l,h,w=solve(R,cap,())
    print("CAP ROOT",cap,o,l.bit_count(),h,flush=True)
    if o[0]=="SURVIVES":
        for t in roots: jobs.append((cap,(t,),(14,),R,l))
while jobs and monotonic()-start<258:
    cap,pins,act,G,ol=jobs.pop(0)
    B=extend(G,ol,pins[-1],len(pins)==1)
    o,l,h,w=solve(B,cap,act)
    stats[cap,len(pins),o[0]]+=1
    print(cap,pins,"active",act,"types",len(B[1]),"live",l.bit_count(),o,h,flush=True)
    if o[0]!="SURVIVES": continue
    bs,raw,why=split(B[1],l,pins,w)
    print("obligation",why,raw,bs,flush=True)
    if len(pins)>=5 or len(bs)>12:
        deferred.append((cap,pins,bs)); continue
    active=act+(len(B[0]),) if why==("active",) else act
    jobs.extend((cap,pins+(t,),active,B,l) for t in bs)
print("totals",dict(stats),"deferred",deferred,"pending",[(a,b) for a,b,*_ in jobs],flush=True)
```
