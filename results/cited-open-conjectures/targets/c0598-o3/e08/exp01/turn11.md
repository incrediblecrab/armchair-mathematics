```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np

start=monotonic()
m=7
Q=127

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

def add(A,t):
    return [a|((t>>i&1)<<len(A)) for i,a in enumerate(A)]+[t]

def core(pins):
    A=[(Q^(1<<i))|(1<<(7+i)) for i in range(7)]
    A += [(1<<i)|([256,128,0,0,0,0,0][i]) for i in range(7)]
    for t in pins: A=add(A,t)
    return A

def tables(A,only01):
    k=len(A)
    privs=[[v for v in range(m,k) if (A[v]&Q)==1<<i] for i in range(m)]
    def valid(B,colors):
        for marks in product(*colors):
            edges=[(i,j) for i,j in C(range(m),2) if B[marks[i]]>>marks[j]&1]
            if len(edges)>1 or (only01 and any(pair!=(0,1) for pair in edges)): return False
        return True
    assert valid(A,privs)
    T=np.arange(1<<k,dtype=np.uint32); T=T[(T&Q)!=0]
    for S in C(range(k),5):
        d=one.get(loc(A,S))
        if d is not None: T=T[d[pr(T,S)]]
    masks=[sum(1<<v for j,vs in enumerate(privs) if i!=j for v in vs) for i in range(m)]
    def sig(t): return (t&Q)|(t&masks[(t&Q).bit_length()-1])
    @lru_cache(None)
    def single(t):
        c=(t&Q).bit_length()-1
        z=privs.copy(); z[c]=[k]
        return valid(add(A,t),z)
    T=np.array([t for t in map(int,T) if (t&Q).bit_count()!=1 or single(sig(t))],dtype=np.uint32)
    n=len(T); L=[[(1<<n)-1]*n for _ in range(2)]
    for S in C(range(k),4):
        rr=two.get(loc(A,S))
        if not rr: continue
        x=pr(T,S)
        groups=[np.flatnonzero(x==i).tolist() for i in range(16)]
        bb=[pack(x==i) for i in range(16)]
        for (e,i),bad in rr.items():
            b=~sum(bb[j] for j in bad)
            if b!=-1:
                for j in groups[i]: L[e][j]&=b
    groups=defaultdict(list)
    for i,t in enumerate(map(int,T)):
        if (t&Q).bit_count()==1: groups[sig(t)].append(i)
    for (t,it),(u,iu) in C(groups.items(),2):
        c=(t&Q).bit_length()-1; d=(u&Q).bit_length()-1
        if c==d: continue
        z=privs.copy(); z[c]=[k]; z[d]=[k+1]
        for e in (0,1):
            if not valid(add(add(A,t),u|(e<<k)),z):
                a=~sum(1<<i for i in it); b=~sum(1<<i for i in iu)
                for i in it: L[e][i]&=b
                for i in iu: L[e][i]&=a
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

    @lru_cache(None)
    def reach(m):
        v=0
        for i in bits(m):
            v|=adj[i]
            if v&U==U: break
        return v&U

    # Additional terminal test. With g held, each real robber component
    # sits inside an abstract component of U minus N[g]. If x in N(g)
    # touches that component, do NOT assume it touches the real component.
    # Instead certify that every possible boundary x in the pinned Q
    # seeing the robber can clear its real component: both mobiles go to x.
    # Every component D remaining after N[x] is removed must have a vertex
    # y adjacent to x and complete to D. Failure entails an induced rooted
    # x-y-u-v with y,u,v in the real component. Such a path is impossible
    # if some pinned z adjacent to g misses x and the whole abstract component.
    cleared=[]
    for g in range(m):
        missing=U&~cover[g]; won=0
        while missing:
            c=missing&-missing; f=c
            while f:
                f=reach(f)&missing&~c; c|=f
            missing^=c
            xs=[x for x in range(m) if x!=g and (cover[x]&c)]
            if xs and all(any(z!=x and not (A[x]>>z&1) and not (cover[z]&c)
                              for z in bits(A[g])) for x in xs):
                won|=c
        cleared.append(won)

    rows=[[U&~(cover[g]|cover[a]|cover[b]|cleared[g]) for g in range(m)] for a,b in ps]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for row in rows for x in row))
        for j,row in enumerate(rows):
            if 0 in row: return ("WIN",row.index(0),*ps[j]),hist,set(),list(map(int.bit_count,cleared))
        common=[]
        for row in rows:
            v=U
            for z in row:
                v&=reach(z)
                if not v: break
            common.append(v)
        reach.cache_clear()
        new=[]
        for row,op in zip(rows,moves):
            v=U
            for j in op:
                v&=common[j]
                if not v: break
            new.append([x&v for x in row])
        if new==rows:
            return "SURVIVES",hist,{z for row in rows for z in row if not z>>n},list(map(int.bit_count,cleared))
        rows=new

def reduce(A,T,L):
    live=(1<<len(T))-1; pure,cond=obligations(A,T)
    co=[a|b for a,b in zip(*L)]
    while True:
        while True:
            old=live
            for w in sorted(pure,key=int.bit_count):
                w&=live
                if not w: return "NO_WITNESS",live,[],set(),[]
                for i in bits(live&~w):
                    if not co[i]&w: live^=1<<i
            for applies,w,e in cond:
                w&=live
                for i in bits(applies&live):
                    if not L[e][i]&w: live^=1<<i
            if live==old: break
        out,h,ws,cl=game(A,T,L,live)
        if out!="SURVIVES": return out,live,h,set(),cl
        if ws<=pure: return out,live,h,pure,cl
        pure.update(ws)

def split(T,live,pins,pure):
    blocks=defaultdict(list)
    for i in range(m):
        blocks[i<2,tuple((t>>i&1,t>>(m+i)&1) for t in pins)].append(i)
    by=defaultdict(list)
    for j in bits(live):
        t=int(T[j])
        key=(t>>(2*m),tuple(tuple(sorted((t>>i&1)+2*(t>>(m+i)&1) for i in g)) for g in blocks.values()))
        by[key].append(j)
    ix={i:min(int(T[j]) for j in js) for js in by.values() for i in js}
    return min(((tuple(sorted({ix[i] for i in bits(w&live)})),(w&live).bit_count()) for w in pure),
               key=lambda a:(len(a[0]),a[1],a[0]))

# With a one-edge transversal, all transversals have at most one edge:
# orders 3..6 are closed and no single replacement takes <=2 to 7.
# Two different interacting color pairs therefore intersect in one color.
# Pin 01 and 02, using different private vertices of color 0. Only
# the within-color edge to p0 is unspecified. Otherwise 01 is the sole pair.
queue=[(False,(513,)),(False,(641,)),(True,())]
while queue and monotonic()-start<252:
    only,pins=queue.pop(0)
    A=core(pins); T,L=tables(A,only)
    out,live,h,pure,cl=reduce(A,T,L)
    print("sole color pair",only,"pins",pins,"types",len(T),"live",live.bit_count(),
          out,"rounds",h,"guard component terminals",cl,flush=True)
    if out=="SURVIVES":
        bs,raw=split(T,live,pins,pure)
        print("mandatory alternatives",len(bs),"raw",raw,bs,flush=True)
        if 0<len(bs)<=8 and len(pins)<3: queue.extend((only,pins+(t,)) for t in bs)
print("pending",queue,flush=True)
```
