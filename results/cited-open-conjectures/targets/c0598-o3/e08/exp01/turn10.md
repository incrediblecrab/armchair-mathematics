```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np

start=monotonic()
m=7; Q=(1<<m)-1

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
    y=np.zeros(len(T),np.uint8)
    for h,v in enumerate(S): y|=(((T>>v)&1)<<h).astype(np.uint8)
    return y

one=defaultdict(set); two=defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    a=[0]*6
    for i,j in zip(p,p[1:]): a[i]|=1<<j; a[j]|=1<<i
    one[induced(a,range(5))].add(a[5]&31)
    two[induced(a,range(4))][a[4]>>5,a[4]&15].add(a[5]&15)
one={h:np.array([j not in w for j in range(32)]) for h,w in one.items()}

def forbid(A,T,L,sets):
    for S in sets:
        rules=two.get(induced(A,S))
        if not rules: continue
        x=proj(T,S)
        groups=[np.flatnonzero(x==i).tolist() for i in range(16)]
        bb=[pack(x==i) for i in range(16)]
        for (e,i),bad in rules.items():
            b=~sum(bb[j] for j in bad)
            if b!=-1:
                for j in groups[i]: L[e][j]&=b

def extendA(A,t):
    k=len(A)
    return [a|((t>>i&1)<<k) for i,a in enumerate(A)]+[t]

def order(A,marks):
    N=[0]*m
    for i,j in C(range(m),2):
        if A[marks[i]]>>marks[j]&1: N[i]|=1<<j; N[j]|=1<<i
    u=sum(1<<j for j,z in enumerate(N) if z)
    return u.bit_count() if all(not z or z==(u^(1<<j)) for j,z in enumerate(N)) else -1

def root(s):
    A=[(Q^(1<<i))|(1<<(i+m)) for i in range(m)]
    A += [(1<<i)|(((((1<<s)-1)^(1<<i))<<m) if i<s else 0) for i in range(m)]
    T=np.arange(1<<(2*m),dtype=np.uint32); T=T[(T&Q)!=0]
    for S in C(range(2*m),5):
        d=one.get(induced(A,S))
        if d is not None: T=T[d[proj(T,S)]]
    # Every six-subselection must be clique + isolates by turn 9.
    # This implies the same for seven: P3 and 2K2 each fit in six.
    marks=list(range(m,2*m)); k=len(A); assert order(A,marks)==s
    def single(t):
        c=(t&Q).bit_length()-1
        z=marks.copy(); z[c]=k
        return order(extendA(A,t),z)>=0
    T=np.array([t for t in map(int,T) if (t&Q).bit_count()!=1 or single(t)],dtype=np.uint32)
    n=len(T); L=[[(1<<n)-1]*n for _ in range(2)]
    forbid(A,T,L,C(range(k),4))
    groups=defaultdict(list)
    for i,t in enumerate(map(int,T)):
        if (t&Q).bit_count()==1: groups[t&~((t&Q)<<m)].append(i)
    for (t,it),(u,iu) in C(groups.items(),2):
        c=(t&Q).bit_length()-1; d=(u&Q).bit_length()-1
        if c==d: continue
        z=marks.copy(); z[c]=k; z[d]=k+1
        for e in (0,1):
            if order(extendA(extendA(A,t),u|(e<<k)),z)<0:
                a=~sum(1<<i for i in it); b=~sum(1<<i for i in iu)
                for i in it: L[e][i]&=b
                for i in iu: L[e][i]&=a
    return A,T,L

def extend(A,T,L,live,t):
    k=len(A); n=len(T); i=np.flatnonzero(T==t).item()
    assert live>>i&1
    js=[]; vs=[]
    for e in (0,1):
        for j in bits(live & L[e][i]):
            js.append(j); vs.append(int(T[j])|(e<<k))
    B=extendA(A,t); V=np.array(vs,dtype=np.uint32); ix=np.array(js,dtype=np.intp)
    F=[]
    for level in L:
        cache={j:pack(np.unpackbits(np.frombuffer(level[j].to_bytes((n+7)//8,"little"),
                                                   dtype=np.uint8),bitorder="little")[ix])
               for j in set(js)}
        F.append([cache[j] for j in js])
    forbid(B,V,F,(S+(k,) for S in C(range(k),3)))
    return B,V,F

def components(A,M):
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
            cc=list(components(A,B)); miss=M&~D
            if sz==5:
                if not miss and len(cc)==1: pure.add(pack((T&B)==0))
            else:
                applies=(T&miss)==miss
                for c in cc: applies&=(T&c)!=0
                if applies.any(): cond.add((pack(applies),pack((T&B)==0),0))
    for v in range(m,k):
        for j in range(k):
            if v!=j and not A[v]&~(A[j]|1<<j):
                pure.add(pack(((T&(1<<v))!=0)&((T&(1<<j))==0)))
        cond.add((pack((T&A[v])==A[v]),pack((T&(1<<v))!=0),0))
    for j in range(k):
        miss=M&~(A[j]|1<<j)
        cond.add((pack((T&miss)==0),pack((T&(1<<j))==0),1))
    return pure,cond

def game(A,T,L,live):
    k=len(A); n=len(T); U=live|(((1<<(k-m))-1)<<n)
    cover=[pack((T&(1<<i))!=0)|(((A[i]|1<<i)>>m)<<n) for i in range(k)]
    adj=[(L[1][i]&live)|(1<<i)|((int(t)>>m)<<n) for i,t in enumerate(T)]+cover[m:]
    ps=list(CR(range(k),2)); ids={p:j for j,p in enumerate(ps)}
    moves=[sorted({ids[min(x,y),max(x,y)] for x in bits(A[a]|1<<a) for y in bits(A[b]|1<<b)}) for a,b in ps]
    rows=[[U&~(cover[g]|cover[a]|cover[b]) for g in range(m)] for a,b in ps]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for row in rows for x in row))
        for j,row in enumerate(rows):
            if 0 in row: return ("WIN",row.index(0),*ps[j]),hist,set()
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
        if new==rows: return "SURVIVES",hist,{z for row in rows for z in row if not z>>n}
        rows=new

def reduce(A,T,L):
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
        out,h,ws=game(A,T,L,live)
        if out!="SURVIVES": return out,live,h,set()
        if ws<=pure: return out,live,h,pure
        pure.update(ws)

def split(s,T,live,pins,pure):
    blocks=defaultdict(list)
    for i in range(m):
        blocks[i<s,tuple((t>>i&1,t>>(m+i)&1) for t in pins)].append(i)
    by=defaultdict(list)
    for j in bits(live):
        t=int(T[j])
        key=(t>>(2*m),tuple(tuple(sorted((t>>i&1)+2*(t>>(m+i)&1) for i in g)) for g in blocks.values()))
        by[key].append(j)
    ix={i:min(int(T[j]) for j in js) for js in by.values() for i in js}
    opts=[(tuple(sorted({ix[i] for i in bits(w&live)})),(w&live).bit_count()) for w in pure]
    return min(opts,key=lambda a:(len(a[0]),a[1],a[0])) if opts else ((),0)

for s in (3,4,5,6,2):
    if monotonic()-start>252:
        print("not started: s =",s,flush=True); break
    G=root(s); out,live,h,pure=reduce(*G)
    print("seven colors, s",s,"root",len(G[1]),live.bit_count(),out,h,flush=True)
    if out!="SURVIVES": continue
    bs,raw=split(s,G[1],live,(),pure)
    print("mandatory pin orbits",bs,"raw",raw,flush=True)
    for t in bs:
        if monotonic()-start>260 or len(bs)>10:
            print("remaining one-pin tasks",bs[bs.index(t):],flush=True); break
        B=extend(*G,live,t); z,l,h,w=reduce(*B)
        print("s",s,"pin",t,"types",len(B[1]),"live",l.bit_count(),z,h,
              "next" if z=="SURVIVES" else "",split(s,B[1],l,(t,),w) if z=="SURVIVES" else "",flush=True)
```
