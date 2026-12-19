```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations
from collections import defaultdict, Counter
from functools import lru_cache
import numpy as np

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def code(A,S):
    return sum(((A[i]>>j)&1)<<k for k,(i,j) in enumerate(C(S,2)))

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

one=defaultdict(set)
two=defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    a=[0]*6
    for i,j in zip(p,p[1:]):
        a[i]|=1<<j; a[j]|=1<<i
    one[code(a,range(5))].add(a[5]&31)
    two[code(a,range(4))][a[4]>>5,a[4]&15].add(a[5]&15)
one={h:np.array([j not in d for j in range(32)]) for h,d in one.items()}

def projection(T,S):
    c=np.zeros(len(T),np.uint8)
    for j,v in enumerate(S): c|=(((T>>v)&1)<<j).astype(np.uint8)
    return c

def allowed(T,A):
    for S in C(range(len(A)),5):
        d=one.get(code(A,S))
        if d is not None: T=T[d[projection(T,S)]]
    return T

def graph(s):
    return [(63^(1<<i))|(64<<i) for i in range(6)]+[
        (1<<i)|((((1<<s)-1)^(1<<i))<<6 if i<s else 0) for i in range(6)]

def clique_order(p):
    u=sum(1<<i for i in range(6) if p[i])
    return u.bit_count() if all(not x or x==(u^(1<<i)) for i,x in enumerate(p)) else -1

def accept_reps(s,t,u=None,e=0):
    c=(t&63).bit_length()-1
    d=(u&63).bit_length()-1 if u is not None else -1
    if c==d: return True
    p=[0]*6
    for i,j in C(range(6),2):
        if {i,j}=={c,d}: b=e
        elif i==c or j==c: b=t>>(6+(i if j==c else j))&1
        elif i==d or j==d: b=u>>(6+(i if j==d else j))&1
        else: b=j<s
        if b: p[i]|=1<<j; p[j]|=1<<i
    return 0<=clique_order(p)<=s

def relations(T,A,s):
    n=len(T); E=(1<<n)-1; L=[[E]*n for _ in range(2)]
    for S in C(range(len(A)),4):
        rr=two.get(code(A,S))
        if not rr: continue
        c=projection(T,S)
        groups=[np.flatnonzero(c==j).tolist() for j in range(16)]
        bb=[pack(c==j) for j in range(16)]
        for (e,i),bad in rr.items():
            b=~sum(bb[j] for j in bad)
            if b!=-1:
                for x in groups[i]: L[e][x]&=b
    priv=[(i,int(t)) for i,t in enumerate(T) if int(t&63).bit_count()==1]
    for (i,t),(j,u) in C(priv,2):
        for e in (0,1):
            if not accept_reps(s,t,u,e):
                L[e][i]&=~(1<<j); L[e][j]&=~(1<<i)
    return L

def components(A,B):
    while B:
        c=B&-B; f=c
        while f:
            v=0
            for i in bits(f): v|=A[i]
            f=v&B&~c; c|=f
        yield c
        B^=c

def obligations(A,T):
    k=len(A); M=(1<<k)-1; pure=set(); other=set()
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
                if applies.any(): other.add((pack(applies),pack((T&B)==0)))
    return sorted(pure,key=int.bit_count),list(other)

def game(A,T,L,live):
    k=len(A); n=len(T); allr=live|(((1<<(k-6))-1)<<n)
    cover=[pack((T&(1<<i))!=0)|(((A[i]|1<<i)>>6)<<n) for i in range(k)]
    adj=[(L[1][i]&live)|(1<<i)|((int(t)>>6)<<n) for i,t in enumerate(T)]+cover[6:]
    P=list(CR(range(k),2)); ids={p:j for j,p in enumerate(P)}
    moves=[sorted({ids[min(x,y),max(x,y)] for x in bits(A[a]|1<<a) for y in bits(A[b]|1<<b)}) for a,b in P]
    rows=[[allr&~(cover[g]|cover[a]|cover[b]) for g in range(6)] for a,b in P]; hist=[]
    while True:
        hist.append(sum(x.bit_count() for row in rows for x in row))
        for j,row in enumerate(rows):
            if 0 in row: return (row.index(0),*P[j]),hist,rows
        @lru_cache(None)
        def pre(m):
            v=0
            for j in bits(m):
                v|=adj[j]
                if v&allr==allr: break
            return v
        common=[]
        for row in rows:
            v=allr
            for m in row:
                v&=pre(m)
                if not v: break
            common.append(v)
        pre.cache_clear()
        new=[]
        for row,op in zip(rows,moves):
            v=allr
            for j in op:
                v&=common[j]
                if not v: break
            new.append([x&v for x in row])
        if new==rows: return None,hist,rows
        rows=new

def reduce(A,T,L):
    n=len(T); live=(1<<n)-1; pure,other=obligations(A,T)
    co=[a|b for a,b in zip(*L)]; stages=[]
    while True:
        old=live
        for w in pure:
            w&=live
            if not w: return "CD5",stages,live,[]
            for i in bits(live&~w):
                if not co[i]&w: live^=1<<i
        for applies,w in other:
            w&=live
            for i in bits(live&applies):
                if not L[0][i]&w: live^=1<<i
        opening,h,rows=game(A,T,L,live)
        stages.append((live.bit_count(),h[0],h[-1]))
        if opening is not None: return ("WIN",opening),stages,live,[]
        ws={m for row in rows for m in row if not m>>n}
        for w in sorted(ws,key=int.bit_count):
            w&=live
            if not w: return "NO_OPENING_REPLY",stages,live,[]
            for i in bits(live&~w):
                if not co[i]&w: live^=1<<i
        if live==old: return "SURVIVES",stages,live,sorted(ws|set(pure),key=int.bit_count)

for s in (0,2,3,4,5,6):
    A=graph(s); T=np.arange(4096,dtype=np.uint32)
    T=allowed(T[(T&63)!=0],A)
    assert clique_order([a>>6 for a in A[6:]])==s
    T=np.array([t for t in map(int,T) if (t&63).bit_count()!=1 or accept_reps(s,t)],dtype=np.uint32)
    L=relations(T,A,s)
    out,st,live,ws=reduce(A,T,L)
    print("max colorful clique",s,"types",len(T),"result",out,"stages",st,flush=True)
    if not ws: continue
    # Colors 0..s-1 and s..5 can each be permuted freely. A trace orbit
    # records its four counts (neither, Q only, private only, both) per block.
    def orbit(t):
        return tuple(tuple(sum(((t>>i&1)+2*(t>>(6+i)&1))==v for i in block)
                           for v in range(4)) for block in (range(s),range(s,6)))
    byorb=defaultdict(list)
    for i in bits(live): byorb[orbit(int(T[i]))].append(i)
    idx={i:min(int(T[j]) for j in js) for js in byorb.values() for i in js}
    choices=[(tuple(sorted({idx[i] for i in bits(m&live)})),(m&live).bit_count()) for m in ws]
    best=min(choices,key=lambda p:(len(p[0]),p[1],p[0]))
    print("live orbits",len(byorb),"smallest mandatory pin split",
          len(best[0]),"raw",best[1],"canonical masks",best[0],flush=True)
```


