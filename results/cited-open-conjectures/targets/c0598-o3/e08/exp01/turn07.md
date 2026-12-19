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

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def local(A,S):
    return sum(((A[i]>>j)&1)<<k for k,(i,j) in enumerate(C(S,2)))

def proj(T,S):
    v=np.zeros(len(T),np.uint8)
    for k,i in enumerate(S): v|=(((T>>i)&1)<<k).astype(np.uint8)
    return v

one=defaultdict(set); two=defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    a=[0]*6
    for i,j in zip(p,p[1:]): a[i]|=1<<j; a[j]|=1<<i
    one[local(a,range(5))].add(a[5]&31)
    two[local(a,range(4))][a[4]>>5,a[4]&15].add(a[5]&15)
one={h:np.array([j not in d for j in range(32)]) for h,d in one.items()}

def forbid(A,T,L,sets):
    for S in sets:
        rules=two.get(local(A,S))
        if not rules: continue
        c=proj(T,S); js=[np.flatnonzero(c==j).tolist() for j in range(16)]
        bb=[pack(c==j) for j in range(16)]
        for (e,i),bad in rules.items():
            b=~sum(bb[j] for j in bad)
            if b!=-1:
                for j in js[i]: L[e][j]&=b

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
        cache={}
        for j in set(js):
            raw=np.frombuffer(level[j].to_bytes((n+7)//8,"little"),dtype=np.uint8)
            cache[j]=pack(np.unpackbits(raw,bitorder="little")[ix])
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

# In a genuine evasive graph, take the minimum Q-trace size d of
# a robber in an unrestricted winning state with all three cops in Q.
# There is such a state with d<=3: open on three distinct Q vertices.
# Only when all cops are in Q is the trace-size bound imposed.
def game(A,T,L,live,d,r):
    k=len(A); n=len(T); U=live|(((1<<(k-6))-1)<<n)
    cover=[pack((T&(1<<i))!=0)|(((A[i]|1<<i)>>6)<<n) for i in range(k)]
    adj=[(L[1][i]&live)|(1<<i)|((int(t)>>6)<<n) for i,t in enumerate(T)]+cover[6:]
    ps=list(CR(range(k),2)); ids={p:j for j,p in enumerate(ps)}
    moves=[sorted({ids[min(x,y),max(x,y)] for x in bits(A[a]|1<<a) for y in bits(A[b]|1<<b)}) for a,b in ps]
    large=pack(np.array([(int(t)&63).bit_count()>=d for t in T],bool))
    large|=sum(1<<(n+v-6) for v in range(6,k) if (A[v]&63).bit_count()>=d)
    rows=[[(large if b<6 else U)&U&~(cover[g]|cover[a]|cover[b]) for g in range(6)] for a,b in ps]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for row in rows for x in row))
        for j,row in enumerate(rows):
            if 0 in row: return "WIN",hist,set(),0
        active=0
        for row,(_,b) in zip(rows,ps):
            if b<6:
                for m in row: active|=m
        if r is not None and not (active>>(n+r-6)&1):
            return "PIN_NOT_ACTIVE",hist,set(),0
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
                # The active pin must answer EVERY all-Q move in the
                # same graph, via a neighbor or pass, not just some type.
                for row,(_,b) in zip(rows,ps):
                    if b>=6: continue
                    for m in row:
                        z=m&cover[r]
                        if not z>>n: ws.add(z)
            return "SURVIVES",hist,ws,active
        rows=new

def reduce(A,T,L,d,r):
    live=(1<<len(T))-1; pure,cond=obligations(A,T)
    co=[a|b for a,b in zip(*L)]
    while True:
        while True:
            old=live
            for w in sorted(pure,key=int.bit_count):
                w&=live
                if not w: return "NO_WITNESS",live,[],set(),0
                for i in bits(live&~w):
                    if not co[i]&w: live^=1<<i
            for applies,w,e in cond:
                w&=live
                for i in bits(applies&live):
                    if not L[e][i]&w: live^=1<<i
            if live==old: break
        out,h,ws,active=game(A,T,L,live,d,r)
        if out!="SURVIVES": return out,live,h,set(),0
        if ws<=pure: return out,live,h,pure,active
        pure.update(ws)

def orbit_index(T,live,pins,r):
    blocks=defaultdict(list)
    for i in range(6):
        blocks[(r==6+i,tuple((t>>i&1,t>>(6+i)&1) for t in pins))].append(i)
    by=defaultdict(list)
    for j in bits(live):
        t=int(T[j])
        key=(t>>12,tuple(tuple(sorted((t>>i&1)+2*(t>>(6+i)&1) for i in g)) for g in blocks.values()))
        by[key].append(j)
    return {i:min(int(T[j]) for j in js) for js in by.values() for i in js}

start=monotonic(); base=root(); queue=[]; stats=Counter()
for d in (1,2,3):
    A,T,L=base; r=6 if d==1 else None
    out,live,h,pure,active=reduce(A,T,L,d,r)
    print("ROOT",d,out,live.bit_count(),h,flush=True)
    if out!="SURVIVES": continue
    ix=orbit_index(T,live,(),r)
    if d>1:
        m=pack(np.array([(int(t)&63).bit_count()==d for t in T],bool))
        bs=sorted({ix[i] for i in bits(m&live&active)})
    else:
        bs,raw=min(((tuple(sorted({ix[i] for i in bits(m&live)})),(m&live).bit_count()) for m in pure),
                   key=lambda a:(len(a[0]),a[1],a[0]))
    print("first pin orbits",d,bs,flush=True)
    for t in bs: queue.append((d,(t,),6 if d==1 else 12,base,live))
while queue:
    if monotonic()-start>261:
        print("not run",[(d,p) for d,p,_,_,_ in queue][:60],len(queue)); break
    d,pins,r,G,parlive=queue.pop(0)
    B,V,F=extend(*G,parlive,pins[-1])
    out,live,h,pure,active=reduce(B,V,F,d,r)
    stats[d,len(pins),out]+=1
    print("BRANCH",d,pins,out,len(V),live.bit_count(),h,flush=True)
    if out=="SURVIVES":
        ix=orbit_index(V,live,pins,r)
        bs,raw=min(((tuple(sorted({ix[i] for i in bits(m&live)})),(m&live).bit_count()) for m in pure),
                   key=lambda a:(len(a[0]),a[1],a[0]))
        print("required alternatives",d,pins,"raw",raw,"orbits",bs,flush=True)
        if len(pins)==1 and 0<len(bs)<=10:
            queue.extend((d,pins+(u,),r,(B,V,F),live) for u in bs)
print("totals",dict(stats),flush=True)
```
