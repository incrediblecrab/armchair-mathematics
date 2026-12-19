```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path
from time import monotonic
import networkx as nx
import numpy as np

def idx(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

def pathsets(G,k):
    def go(v,allowed,depth,start):
        opt = G[v] & allowed
        if depth == k-1:
            return (opt >> (start+1)).bit_count()
        return sum(go(w,allowed & ~G[v],depth+1,start) for w in idx(opt))
    full = (1<<len(G))-1
    return sum(go(v,full ^ (1<<v),1,v) for v in range(len(G)))

def has6(G):
    def go(v,allowed,depth):
        opt = G[v] & allowed
        if depth == 5:
            return bool(opt)
        return any(go(w,allowed & ~G[v],depth+1) for w in idx(opt))
    full = (1<<len(G))-1
    return any(go(v,full ^ (1<<v),1) for v in range(len(G)))

def kernel(G,k):
    n=len(G)
    H=[x|1<<i for i,x in enumerate(G)]
    adj=[list(idx(x)) for x in H]
    allv=(1<<n)-1
    T=np.full((n,)*k,allv,dtype=np.uint32)
    for i in range(k):
        shp=[1]*k
        shp[i]=n
        T &= np.array([allv^m for m in H],dtype=np.uint32).reshape(shp)
    tabs=[]
    for i in range(0,n,8):
        tab=[0]*256
        for m in range(1,256):
            j=i+(m&-m).bit_length()-1
            tab[m]=tab[m&(m-1)] | (H[j] if j<n else 0)
        tabs.append(np.array(tab,dtype=np.uint32))
    rounds=0
    while T.all():
        U=np.zeros_like(T)
        for i,tab in enumerate(tabs):
            U |= tab[(T>>(8*i))&255]
        for axis in range(k):
            V=np.moveaxis(U,axis,0)
            U=np.moveaxis(np.stack([np.bitwise_and.reduce(V[L],axis=0)
                                    for L in adj]),0,axis)
        U &= T
        rounds+=1
        if np.array_equal(U,T):
            return False,rounds
        T=U
    return True,rounds

# Replay every completed relaxation, not the timed-out branches.
examples=[
(393472,512,1024,6293504,4096,8384,16544,32864,1040385,1171458,1171460,14802952,1171472,1122080,1122112,1122176,65280,524545,524545,393472,62976,8390664,8390664,6293504),
(196736,256,3146240,1024,2048,8392704,8192,508417,544770,7357572,49672,544784,8931616,540736,16256,1152,262273,262273,196736,14592,4194820,4194820,3146240,4128),
(9175296,786944,7341304,7342324,7344364,6299868,5259452,3178620,261121,261122,9241348,9241352,9241360,10322720,11338560,13443968,8453888,9175808,195587,195587,6299868,5259452,3178620,261121),
(1573120,1704448,14681336,14682356,12587244,14688476,10502332,6324348,261121,392194,1770244,1786632,3867408,1770272,5966656,10158976,65280,326914,1704448,326659,326659,12587244,10502332,6324348),
(786688,512,1024,6293744,7344360,7348440,5259448,3178616,260097,915458,915460,10290952,9242384,9242400,11339584,13436800,8453888,786688,196097,196097,6293744,5259448,3178616,129024),
(524544,655872,132096,14682352,14684392,12591320,10502328,6324344,261121,391170,653572,1775368,1773328,3868448,5965632,10160000,65280,325894,655872,326659,63488,12591320,10502328,6324344),
(256,512,787456,2048,6295776,4202704,6308016,2130032,258049,260098,1961988,258568,200464,2314016,208704,4394880,8453888,64256,1049604,1049604,787456,4202704,2130032,65536),
(256,512,1573888,2048,12587232,8397008,12599472,4227184,520193,258050,3796996,520200,241424,4284192,241472,8478592,65280,23296,2304,2098180,2098180,1573888,8397008,4227184),
(393472,512,1024,2048,4096,8384,16544,32864,1040385,15851522,15851524,15851528,15851536,3219232,3219264,3219328,65280,524545,524545,393472,12647936,12647936,3153408,3153408),
(256,512,787456,2048,4096,8192,12599424,10649664,246785,260098,2081028,250376,248336,246304,2178880,4276096,8453888,4210560,1049604,1049604,787456,12599424,10649664,6357184),
(256,512,1024,3934208,4096,8192,8405120,4227136,247297,259330,250628,4046856,247312,246304,4276032,8470400,65280,14080,2623496,1312776,2623496,1312776,8405120,4227136)]
for i,G in enumerate(examples):
    bad=[(u,v) for u,v in combinations(range(24),2) if ((G[u]>>v)^(G[v]>>u))&1]
    if len(G)!=24 or bad or any((x>>u)&1 or x>>24 for u,x in enumerate(G)):
        print("transcription error",i,bad,flush=True)
        continue
    wins=[kernel(G,k) for k in (1,2,3)]
    print("full graph",i,"P5,P6 sets",pathsets(G,5),pathsets(G,6),
          "1,2,3 cop kernels",wins,flush=True)

# If h parked is not winning with two roamers, there is some connected
# induced Q in R requiring >=3 cops. Take one of minimum order. If
# N_Q(u)-{v} is contained in N_Q(v), delete u and project it to v.
# On a projected capture at v, one cop guards v and its neighborhood;
# the other can walk to u. Q-u is connected. Thus no such fold occurs.
# In particular the neighborhoods of any independent twin class of the
# marked core, into the extra vertices of Q, must be an antichain if
# that class is the entire representative part of Q and has no edges.
#
# For (Delta,d,s)=(9,9,9) there are just FIVE extras. Exhaust ALL
# connected fold-free P6-free Q with vertex-cover number <=5, even
# allowing more than nine marked representatives. Each vertex off the
# cover has a distinct, nonempty neighborhood in an antichain of subsets.
def antichains(m):
    def gen(available,seq):
        yield tuple(seq)
        while available:
            lo=available&-available
            a=lo.bit_length()-1
            available^=lo
            yield from gen(available & incomparable[a],seq+[a])
    incomparable=[sum(1<<b for b in range(1,1<<m)
                      if a & ~b and b & ~a) for a in range(1<<m)]
    return list(gen((1<<(1<<m))-2,[]))

def conn(G):
    c=front=1
    while front:
        z=0
        for i in idx(front):
            z|=G[i]
        front=z & ~c
        c|=front
    return c==(1<<len(G))-1

atlas=nx.graph_atlas_g()
badQ=[]
for m in range(1,6):
    ac=antichains(m)
    base=[tuple(sum(1<<w for w in a[v]) for v in range(m))
          for a in atlas if len(a)==m]
    hist=Counter()
    for seq in ac:
        n=m+len(seq)
        if n<3:
            continue
        extra=[sum(1<<(m+i) for i,a in enumerate(seq) if (a>>v)&1)
               for v in range(m)]
        for H in base:
            G=[a|b for a,b in zip(H,extra)]+list(seq)
            hist['tested']+=1
            # Outside/inside or inside/inside folds suffice for early rejection.
            # Inside this search one need not assume any lower bound on |Q|.
            if any(not (G[u]&~(G[v]|(1<<v)))
                   for u in range(n) for v in range(n) if u!=v):
                continue
            if not conn(G):
                continue
            hist['foldfree_connected']+=1
            if has6(G):
                continue
            hist['P6free']+=1
            # A dominating pair wins immediately, avoiding a game allocation.
            allv=(1<<n)-1
            if any(G[u]|G[v]|(1<<u)|(1<<v)==allv for u,v in combinations(range(n),2)):
                hist['dompair']+=1
                continue
            win,_=kernel(G,2)
            hist['2win' if win else '2evade']+=1
            if not win:
                badQ.append((m,H,seq,tuple(G)))
    print("cover",m,"unlabeled cover graphs",len(base),"labeled antichains",len(ac),
          "exact counts",sorted(hist.items()),flush=True)
print("resistant cores at cover <=5",len(badQ),badQ[:3],flush=True)

# Continue the full-completion relaxation with an existential minimal Q.
# Omission of unselected h-neighbors is a relaxation only; an UNSAT
# result remains valid. No RESISTANT_Q is itself a counterexample.
saved=Path("representative_core_6ezwlfmg.py")
if saved.is_file():
    ns={}
    exec(compile(saved.read_text(),str(saved),"exec"),ns)
    for cap,d,s,ind,sec in [(9,9,9,3,44),(9,9,9,5,14),(7,7,7,3,28),
                             (8,8,8,3,28),(8,8,8,4,28),(9,9,8,0,22),
                             (9,8,8,0,22)]:
        p,b=ns["group"](cap,d,s)[ind]
        if not any(p) and 23-d-s<=5 and not badQ:
            print("cell/core",(cap,d,s),ind,"EXHAUSTED by vertex-cover census",flush=True)
            continue
        print("cell/core",(cap,d,s),ind,ns["search"](cap,d,p,b,sec),flush=True)
else:
    print("Previous module not persisted; the cover census and full-game replays above are independent.",flush=True)
```
