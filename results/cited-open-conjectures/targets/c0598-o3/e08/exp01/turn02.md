```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="p6-domclique-"))
print("WORK", work, flush=True)
src = r'''
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations
from collections import defaultdict, Counter
from functools import lru_cache
import numpy as np
import networkx as nx
import pickle
from pathlib import Path

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def pack(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(),"little")

def local(A,S):
    return sum(((A[i]>>j)&1)<<k for k,(i,j) in enumerate(comb(S,2)))

def table(k):
    d=defaultdict(set)
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        a=[0]*6
        for i,j in zip(p,p[1:]):
            a[i]|=1<<j; a[j]|=1<<i
        M=(1<<k)-1
        if k==5: d[local(a,range(k))].add(a[5]&M)
        else: d[(local(a,range(k)),(a[4]>>5)&1,a[4]&M)].add(a[5]&M)
    return d

one={h:np.array([i not in v for i in range(32)]) for h,v in table(5).items()}
two=defaultdict(list)
for (h,e,i),v in table(4).items(): two[h].append((e,i,tuple(sorted(v))))

def proj(T,S):
    a=np.zeros(len(T),np.uint8)
    for j,i in enumerate(S): a|=(((T>>i)&1)<<j).astype(np.uint8)
    return a

def cores():
    for aid,g in enumerate(nx.graph_atlas_g()):
        if len(g)!=6: continue
        p=[sum(1<<j for j in g[i]) for i in range(6)]
        for S in comb(range(6),4):
            m=sum(1<<i for i in S)
            if sorted((p[i]&m).bit_count() for i in S) in ([1,1,2,2],[1,1,1,1],[0,1,1,2]): break
        else:
            yield aid,[(63^(1<<i))|(1<<(i+6)) for i in range(6)]+[(1<<i)|(p[i]<<6) for i in range(6)]

def data(A, nonempty=True, T=None):
    k=len(A)
    if T is None:
        T=np.arange(1<<k,dtype=np.uint32)
    else: T=np.array(T,dtype=np.uint32)
    if nonempty: T=T[(T&63)!=0]
    for S in comb(range(k),5):
        d=one.get(local(A,S))
        if d is not None: T=T[d[proj(T,S)]]
    n=len(T); E=(1<<n)-1
    allow=[[E]*n for _ in range(2)]
    for S in comb(range(k),4):
        rules=two.get(local(A,S))
        if not rules: continue
        c=proj(T,S)
        groups=[np.flatnonzero(c==j).tolist() for j in range(16)]
        masks=[pack(c==j) for j in range(16)]
        for e,i,bad in rules:
            if not groups[i]: continue
            b=~sum(masks[j] for j in bad)
            if b!=-1:
                a=allow[e]
                for t in groups[i]: a[t]&=b
    return list(map(int,T)),allow

def conn(A,M):
    if not M: return False
    s=M&-M; f=s
    while f:
        v=0
        for i in bits(f): v|=A[i]
        f=v&M&~s; s|=f
    return s==M

def moves(A):
    k=len(A); pairs=list(cwr(range(k),2)); ids={p:j for j,p in enumerate(pairs)}
    opts=[]
    for a,b in pairs:
        opts.append(sorted({ids[min(x,y),max(x,y)] for x in bits(A[a]|1<<a) for y in bits(A[b]|1<<b)}))
    return pairs,opts

def game(A,T,L,live):
    k=len(A); n=len(T); E=(1<<n)-1
    allr=live|(((1<<(k-6))-1)<<n)
    arr=np.array(T,dtype=np.uint32)
    cover=[pack((arr&(1<<i))!=0) | (((A[i]|1<<i)>>6)<<n) for i in range(k)]
    adj=[(L[1][i]&live)|(1<<i)|((t>>6)<<n) for i,t in enumerate(T)]+cover[6:]
    pairs,opts=moves(A)
    safe=[[allr&~(cover[a]|cover[b]|cover[g]) for g in range(6)] for a,b in pairs]
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for row in safe for x in row))
        for i,row in enumerate(safe):
            if 0 in row: return (row.index(0),*pairs[i]),hist,safe
        @lru_cache(None)
        def pre(m):
            s=0
            for j in bits(m):
                s|=adj[j]
                if (s&allr)==allr: break
            return s
        common=[]
        for row in safe:
            v=allr
            for m in row:
                v&=pre(m)
                if not v: break
            common.append(v)
        pre.cache_clear()
        new=[]
        for i,op in enumerate(opts):
            v=allr
            for j in op:
                v&=common[j]
                if not v: break
            new.append([s&v for s in safe[i]])
        if new==safe: return None,hist,safe
        safe=new

# Necessary obligations if there is no connected dominating set of size <=5.
# A five-set consists either entirely of pins, or of four pins plus x.
# For the latter, precompute precisely the x for which the set connects
# and dominates the pins; its witness must be nonadjacent to x.
def obligations(A,T):
    k=len(A); M=(1<<k)-1; arr=np.array(T,dtype=np.uint32)
    pure=[]; withx=[]
    for sz in (4,5):
        for S in comb(range(k),sz):
            B=sum(1<<i for i in S); D=B
            for i in S: D|=A[i]
            miss=M&~D
            if sz==5:
                if not miss and conn(A,B): pure.append(pack((arr&B)==0))
            else:
                applies=(arr&miss)==miss
                remain=B
                while remain:
                    c=remain&-remain; f=c
                    while f:
                        v=0
                        for i in bits(f): v|=A[i]
                        f=v&remain&~c; c|=f
                    applies&=(arr&c)!=0
                    remain^=c
                if applies.any():
                    withx.append((pack(applies),pack((arr&B)==0)))
    return list(set(pure)),list(set(withx))

def reduce_case(A,T,L,live=None,use_dom=True):
    n=len(T); E=(1<<n)-1
    if live is None: live=E
    co=[a|b for a,b in zip(*L)]
    pure,withx=obligations(A,T) if use_dom else ([],[])
    stages=[]
    while True:
        before=live.bit_count()
        for w in pure:
            w&=live
            if not w: return "CD5",stages+[("no witness",before)],0,None
            for i in bits(live&~w):
                if not (co[i]&w): live^=1<<i
        for applies,w in withx:
            w&=live
            for i in bits(applies&live):
                if not (L[0][i]&w): live^=1<<i
        mid=live.bit_count()
        opening,hist,safe=game(A,T,L,live)
        if opening is not None:
            return "WIN",stages+[(before,mid,opening,hist)],live,safe
        # A bad graph must answer EVERY opening on this same graph.
        # If no safe pin answers an opening, some coexisting outside
        # type must do so. Apply that obligation to every assumed type.
        requirements=sorted({m for row in safe for m in row if not (m>>n)},key=int.bit_count)
        for w in requirements:
            w&=live
            if not w: return "OPEN",stages+[(before,mid,"no coexisting reply")],0,None
            for i in bits(live&~w):
                if not (co[i]&w): live^=1<<i
        stages.append((before,mid,live.bit_count(),hist[-1]))
        if live.bit_count()==before: return "OPEN_SURVIVES",stages,live,safe
'''
(work/"engine.py").write_text(src)
exec(compile(src,str(work/"engine.py"),"exec"))
cnt=Counter()
for aid,A in cores():
    T,L=data(A)
    with (work/f"{aid}.pkl").open("wb") as f: pickle.dump((A,T,L),f)
    outcome,stages,live,safe=reduce_case(A,T,L)
    with (work/f"r{aid}.pkl").open("wb") as f: pickle.dump((outcome,live,safe),f)
    cnt[outcome]+=1
    print(aid,outcome,stages,flush=True)
print("TOTAL",dict(cnt))
```
