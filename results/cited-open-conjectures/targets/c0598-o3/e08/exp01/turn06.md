```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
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

def build(s,pins):
    A=[(63^(1<<i))|(64<<i) for i in range(6)]
    A += [(1<<i)|(((((1<<s)-1)^(1<<i))<<6) if i<s else 0) for i in range(6)]
    for t in pins:
        k=len(A)
        A=[a|((t>>i&1)<<k) for i,a in enumerate(A)]+[t]
    return A

# Every representative selection in a bad graph must be a clique plus
# isolates (the other 20 atlas configurations have a connected dominating
# five-set obstruction). No maximality of the displayed clique is assumed.
def rep_order(A,marks):
    ns=[0]*6
    for i,j in C(range(6),2):
        if A[marks[i]]>>marks[j]&1: ns[i]|=1<<j; ns[j]|=1<<i
    u=sum(1<<j for j,z in enumerate(ns) if z)
    return u.bit_count() if all(not z or z==(u^(1<<j)) for j,z in enumerate(ns)) else -1

def extend(A,t):
    k=len(A)
    return [a|((t>>i&1)<<k) for i,a in enumerate(A)]+[t]

def selection_filter(A,T,orders):
    k=len(A)
    privs=[[v for v in range(6,k) if A[v]&63==1<<i] for i in range(6)]
    assert all(rep_order(A,ms) in orders for ms in product(*privs))
    def sig(t):
        c=(t&63).bit_length()-1
        return (1<<c)|sum(t&(1<<v) for d in range(6) if d!=c for v in privs[d])
    @lru_cache(None)
    def single(t):
        c=(t&63).bit_length()-1
        B=extend(A,t); sel=privs.copy(); sel[c]=[k]
        return all(rep_order(B,ms) in orders for ms in product(*sel))
    T=np.array([t for t in map(int,T) if (t&63).bit_count()!=1 or single(sig(t))],dtype=np.uint32)
    groups=defaultdict(list)
    for i,t in enumerate(map(int,T)):
        if (t&63).bit_count()==1: groups[sig(t)].append(i)
    def apply(L):
        for (t,it),(u,iu) in C(groups.items(),2):
            c=(t&63).bit_length()-1; d=(u&63).bit_length()-1
            if c==d: continue
            sel=privs.copy(); sel[c]=[k]; sel[d]=[k+1]
            for e in (0,1):
                B=extend(extend(A,t),u|(e<<k))
                if not all(rep_order(B,ms) in orders for ms in product(*sel)):
                    b=~sum(1<<j for j in iu); a=~sum(1<<i for i in it)
                    for i in it: L[e][i]&=b
                    for j in iu: L[e][j]&=a
    return T,apply

def tables(A,orders):
    k=len(A)
    T=np.arange(1<<k,dtype=np.uint32); T=T[(T&63)!=0]
    for S in C(range(k),5):
        d=one.get(local(A,S))
        if d is not None: T=T[d[proj(T,S)]]
    T,extra=selection_filter(A,T,orders)
    n=len(T); L=[[(1<<n)-1]*n for _ in range(2)]
    for S in C(range(k),4):
        rules=two.get(local(A,S))
        if not rules: continue
        c=proj(T,S); js=[np.flatnonzero(c==j).tolist() for j in range(16)]
        bb=[pack(c==j) for j in range(16)]
        for (e,i),bad in rules.items():
            b=~sum(bb[j] for j in bad)
            if b!=-1:
                for j in js[i]: L[e][j]&=b
    extra(L)
    return T,L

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

def game(A,T,L,live):
    k=len(A); n=len(T); U=live|(((1<<(k-6))-1)<<n)
    cover=[pack((T&(1<<i))!=0)|(((A[i]|1<<i)>>6)<<n) for i in range(k)]
    adj=[(L[1][i]&live)|(1<<i)|((int(t)>>6)<<n) for i,t in enumerate(T)]+cover[6:]
    ps=list(CR(range(k),2)); ids={p:j for j,p in enumerate(ps)}
    moves=[sorted({ids[min(x,y),max(x,y)] for x in bits(A[a]|1<<a) for y in bits(A[b]|1<<b)}) for a,b in ps]
    rows=[[U&~(cover[g]|cover[a]|cover[b]) for g in range(6)] for a,b in ps]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for row in rows for x in row))
        for j,row in enumerate(rows):
            if 0 in row: return (row.index(0),*ps[j]),hist,set()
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
        if new==rows: return None,hist,{m for row in rows for m in row if not m>>n}
        rows=new

def reduce(A,T,L):
    live=(1<<len(T))-1; pure,cond=obligations(A,T)
    co=[a|b for a,b in zip(*L)]
    while True:
        while True:
            old=live
            for w in sorted(pure,key=int.bit_count):
                w&=live
                if not w: return "NO_WITNESS",live,[],[]
                for i in bits(live&~w):
                    if not co[i]&w: live^=1<<i
            for applies,w,e in cond:
                w&=live
                for i in bits(applies&live):
                    if not L[e][i]&w: live^=1<<i
            if live==old: break
        op,h,ws=game(A,T,L,live)
        if op is not None: return ("WIN",op),live,h,[]
        if ws<=pure: return "SURVIVES",live,h,pure
        pure.update(ws)

def split(s,pins,T,live,pure):
    # Simultaneous permutations inside each block of indistinguishable
    # matched pairs. All additional pinned vertices are fixed pointwise.
    groups=defaultdict(list)
    for i in range(6):
        groups[(i<s,tuple((t>>i&1,t>>(6+i)&1) for t in pins))].append(i)
    def orbit(t):
        return (t>>12,tuple(tuple(sorted((t>>i&1)+2*(t>>(6+i)&1) for i in g)) for g in groups.values()))
    by=defaultdict(list)
    for i in bits(live): by[orbit(int(T[i]))].append(i)
    ix={i:min(int(T[j]) for j in js) for js in by.values() for i in js}
    choices=((tuple(sorted({ix[i] for i in bits(m&live)})),(m&live).bit_count()) for m in pure)
    return min(choices,key=lambda p:(len(p[0]),p[1],p[0])) if pure else ((),0)

start=monotonic()
allorders=(0,2,3,4,5,6)
queue=[(s,(),allorders) for s in (2,3,4,5)]+[(6,(),(6,))]
while queue:
    s,pins,orders=queue.pop(0)
    if monotonic()-start>266:
        print("not run",[(a,b) for a,b,_ in [(s,pins,orders)]+queue]); break
    A=build(s,pins); T,L=tables(A,orders)
    out,live,h,pure=reduce(A,T,L)
    print("s",s,"pins",pins,"orders",orders,"types",len(T),"live",live.bit_count(),
          "result",out,"rounds",h,flush=True)
    if out=="SURVIVES":
        bs,raw=split(s,pins,T,live,pure)
        print("mandatory pin options",bs,"raw",raw,flush=True)
        if len(pins)<2 and 0<len(bs)<=12:
            queue.extend((s,pins+(t,),orders) for t in bs)
```
