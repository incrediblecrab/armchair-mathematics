```python
from itertools import combinations_with_replacement, permutations
from collections import Counter
from functools import reduce
from operator import xor

# Two complementary certificates. For paths use the six verified seeds, with
# padding on four sites p|qr|st|u. For cops use only sufficient inequalities,
# not a game-state verifier.
seeds = {
 (2,2,2):(2,"3 12 14 28 88 440"),
 (2,2,3):(3,"7 25 29 8c 98 818"),
 (2,3,3):(3,"7 25 29 51 d0 580"),
 (3,3,3):(3,"7 19 38 1a0 1c0 640"),
 (3,3,4):(4,"f 891 b1 454 c44 b08"),
 (3,4,4):(4,"f 33 131 641 6c0 5880")}
def bits(v):
    while v:
        a=v&-v
        yield a.bit_length()-1
        v-=a
def lab(v):
    return reduce(xor,(i%4 for i in bits(v)),0)
def verify(w,d,t,n):
    assert len(set(w))==6 and all(v.bit_count()==d and v.bit_length()<=4*n for v in w)
    for i in range(6):
        for j in range(i):
            s=lab(w[i])^lab(w[j])
            h=d-(w[i]&w[j]).bit_count()
            if i==j+1: assert s==0 or h==1
            else: assert s and h==t[s-1]

def padded(d,t):
    h=min(t)
    delta=h-(2+h%2)
    base=tuple(v-delta for v in t)
    d0,text=seeds[base]
    w0=[int(z,16) for z in text.split()]
    # Compress away unused seed atoms without changing their colours.
    U=reduce(int.__or__,w0)
    used=[0]*4
    remap={}
    for i in bits(U):
        c=i%4
        remap[i]=4*used[c]+c
        used[c]+=1
    w0=[sum(1<<remap[i] for i in bits(v)) for v in w0]
    best=None
    for y in range(delta//2+1):
        for z in range(delta-2*y+1):
            x=delta-2*y-z
            common=d-d0-x-3*y-3*z
            if common<0: continue
            # x singleton layers and z co-singleton layers; two can share
            # a four-colour allocation. Each pair layer is three matchings.
            counts=used[:]
            G=[0]*4
            def atom(c):
                a=1<<(4*counts[c]+c)
                counts[c]+=1
                return a
            L=[False]*x+[True]*z
            for i,comp in enumerate(L):
                if i < len(L)//2*2:
                    aa=[atom(c) for c in range(4)]
                else:
                    c=min(range(4),key=counts.__getitem__)
                    aa=[atom(c) for _ in range(4)]
                for k in range(4):
                    G[k]|=(reduce(int.__or__,aa)^aa[k]) if comp else aa[k]
            for _ in range(y):
                for partner in (1,2,3):
                    c=min(range(4),key=counts.__getitem__)
                    a,b=atom(c),atom(c)
                    for k in range(4): G[k]|=a if k in (0,partner) else b
            for _ in range(common):
                a=atom(min(range(4),key=counts.__getitem__))
                for k in range(4): G[k]|=a
            w=[v|G[k] for v,k in zip(w0,(0,1,1,2,2,3))]
            n=max(counts)
            verify(w,d,t,n)
            if best is None or n<best[0]: best=(n,w)
    return best[0]

def close_types(T):
    # The required distances of a robber from three cops with a common
    # (d-1)-core differ by at most one. All interval assignments are symmetric.
    L=max(a for a,b in T)
    for h in (L-1,L):
        if h<2: continue
        choices=[tuple(v for v in (h,h+1) if a<=v<=b) for a,b in T]
        for x in choices[0]:
            for y in choices[1]:
                for z in choices[2]:
                    yield tuple(sorted((x,y,z)))

def classify(d):
    iv=[(a,b) for a in range(2,d+1) for b in range(a,d+1)]
    TT=list(combinations_with_replacement(iv,3))
    ns={}
    for h in range(2,d+1):
        for t in [(h,h,h)]+([(h,h,h+1),(h,h+1,h+1)] if h<d else []):
            ns[t]=padded(d,t)
    cm={T:min((ns[t] for t in close_types(T)),default=10**6) for T in TT}
    print("d",d,"close types",len(ns),"worst P6 n",max(ns.values()),
          "gap-dominated for every n",sum(v==10**6 for v in cm.values()),"/",len(TT),flush=True)
    for n in range(d//2+1,max(ns.values())):
        m=4*n
        # Three cyclic consecutive d-blocks spread membership as uniformly as
        # possible. A colour assignment making their three labels distinct is
        # checked explicitly; the fourth label is the only one not covered.
        from random import Random
        rng=Random(1000*d+n)
        blocks=[[(k*d+j)%m for j in range(d)] for k in range(3)]
        colours=list(range(m))
        for _ in range(1000):
            rng.shuffle(colours)
            cops=[sum(1<<colours[i] for i in C) for C in blocks]
            if len(set(map(lab,cops)))==3: break
        assert len(set(map(lab,cops)))==3
        wt=sorted(sum((v>>i)&1 for v in cops) for i in range(m))
        maxsum=3*d-sum(wt[:d])
        minsum=3*d-sum(wt[-d:])
        # Cops 0 and 1 are disjoint. Give them whichever two of the three
        # intervals are wanted by applying a linear permutation of colours.
        assert not(cops[0]&cops[1])
        unresolved=[]
        stat=Counter()
        for T,N in cm.items():
            lo=sorted(a for a,b in T)
            hi=sorted(b for a,b in T)
            if N<=n: typ="P6"
            elif N==10**6: typ="gap"
            elif sum(lo)>maxsum or sum(hi)<minsum: typ="spread"
            elif sum(lo[1:])>m-d or sum(hi[:2])<d: typ="disjoint"
            else:
                typ="unresolved"
                unresolved.append(T)
            stat[typ]+=1
        if d<=10 or n==d//2+1:
            print("  n",n,dict(stat),"first unresolved",unresolved[:1],flush=True)

for d in range(4,15):
    classify(d)
```
