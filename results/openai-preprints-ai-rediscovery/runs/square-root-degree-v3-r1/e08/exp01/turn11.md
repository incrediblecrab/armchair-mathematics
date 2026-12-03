```python
from math import comb, gcd
from collections import Counter, defaultdict
from functools import reduce
from itertools import permutations
from time import monotonic
import numpy as np
import networkx as nx

# Given a radial profile, a small minority shell can force MOST orbit bits,
# not just the 64 cycle pins. Test the actual degree equations on those
# forced bits using all order-2 and order-3 cycle types. On a p-fixed
# input, compute the Newton equation on the cube of whole edge orbits:
# omitted nonfixed Newton masks contribute a multiple of p.
D,n=13,28
samples=[
(0x63b85ff2165f28db,[1,28,0,0,9730,84588,376740,1163676,2915955,6451200,12702438,21441840,29790936,32995900,28213020,17737356,7427875,1571472,20160,187460,299670,153000,30240,840,1785,1540,378,28,0]),
(0x63b85ff2165f28db,[1,28,0,0,9520,82488,369600,1164096,2995965,6728820,13120478,21472920,28637196,30455180,25220940,15618876,6643455,1541232,34440,51100,149940,82860,16660,2100,2835,1680,378,28,0]),
(0x8c16a82ffb05f87e,[0,28,168,1260,12985,85008,366940,1175644,3042522,6700680,12853554,21392952,30099279,34387472,30306720,19141304,7486556,1104348,11844,658140,748503,350976,70420,1260,490,1120,210,0,1])]
def edges(m):return [(i,j) for j in range(m) for i in range(j)]
def eid(a,b):
    if a>b:a,b=b,a
    return b*(b-1)//2+a
E=edges(8)
def mask(es):return sum(1<<eid(a,b) for a,b in es)
def unions(es):
    v=np.zeros(1<<len(es),np.int32)
    for i,e in enumerate(es):v[1<<i:2<<i]=v[:1<<i]|e
    return v
def inventory():
    gs=[g for g in nx.graph_atlas_g() if len(g)==7]
    par=np.array([mask(g.edges()) for g in gs],np.int32)
    perms=np.array(list(permutations(range(7))),np.int32)
    pe=np.array([[1<<eid(p[i],p[j]) for i,j in edges(7)] for p in perms],np.int32)
    ip=np.argsort(perms,axis=1)
    back=np.zeros((5040,128),np.uint8)
    for s in range(1,128):
        b=s&-s
        back[:,s]=back[:,s-b] | (1 << ip[:,b.bit_length()-1])
    ci=np.full(1<<21,-1,np.int16);pi=np.zeros(1<<21,np.int16)
    stars=np.zeros((len(gs),128),np.uint8);sz=np.zeros(len(gs),np.int32)
    seq=np.arange(5040,dtype=np.int16)
    for g,M in enumerate(par):
        ims=np.bitwise_or.reduce(pe[:,[i for i in range(21) if M>>i&1]],axis=1,initial=0)
        aut=np.flatnonzero(ims==M)
        sz[g]=5040//len(aut);ci[ims]=g;pi[ims]=seq
        stars[g]=back[aut].min(axis=0)
    assert np.all(ci>=0)
    def canon(H):
        H=np.asarray(H,dtype=np.int32);key=np.full(len(H),2**30,np.int32)
        for r in range(8):
            def sw(i):return 7 if i==r else r if i==7 else i
            M=np.zeros_like(H)
            for t,(i,j) in enumerate(E):M|=((H>>t)&1)<<eid(sw(i),sw(j))
            lo,hi=M&((1<<21)-1),M>>21
            g=ci[lo].astype(np.int32)
            key=np.minimum(key,128*g+stars[g,back[pi[lo],hi]])
        return key
    H=((np.arange(128,dtype=np.int32)[None,:]<<21)|par[:,None]).ravel()
    keys,idx=np.unique(canon(H),return_inverse=True)
    sizes=np.zeros(len(keys),np.int64)
    np.add.at(sizes,idx,np.repeat(sz,128))
    assert len(keys)==12346 and sum(map(int,sizes))==1<<28
    reps=par[keys//128]|((keys%128)<<21)
    wt=np.array([int(h).bit_count() for h in reps])
    return lambda v:np.searchsorted(keys,canon(v)),sizes,wt,reps
canon,sz,wt,reps=inventory()
def action(p,c):
    perm=list(range(8))
    for j in range(c):
        for i in range(p):perm[j*p+i]=j*p+(i+1)%p
    rem=set(range(28));out=[]
    while rem:
        j=min(rem);h=0
        while j in rem:
            h|=1<<j;rem.remove(j)
            a,b=E[j];j=eid(perm[a],perm[b])
        out.append(h)
    return out
pin=np.unique(np.r_[canon(unions(action(5,1))),canon(unions(action(7,1)))])
assert len(pin)==64

def forced(flags,L):
    known=np.full(len(sz),-1,np.int8)
    known[pin]=[flags>>i&1 for i in range(64)]
    for k in range(29):
        free=np.flatnonzero((wt==k)&(known==-1))
        target=L[k]-int(sz[(wt==k)&(known==1)].sum())
        tot=int(sz[free].sum())
        if not len(free):
            assert target==0
            continue
        minority=int(target>tot-target)
        target=min(target,tot-target)
        counts=Counter(map(int,sz[free]))
        g=reduce(gcd,counts)
        assert target%g==0
        cap=target//g
        def reachable(skip):
            bits=1;cut=(1<<(cap+1))-1
            for v,num in counts.items():
                m=num-int(v==skip);step=1
                while m:
                    h=min(step,m);d=h*(v//g)
                    if d<=cap:bits=(bits | bits<<d)&cut
                    m-=h;step*=2
            return bits
        for v in counts:
            t=reachable(v)
            absent=t>>cap&1
            present=cap>=v//g and t>>(cap-v//g)&1
            assert absent or present
            if not (absent and present):
                known[free[sz[free]==v]]=minority^int(present)
    return known
known=[forced(f,L) for f,L in samples]
print("forced orbit bits per sample",[int((a>=0).sum()) for a in known],flush=True)

# Exact elimination in F2/F3, using Python integers as horizontal bit planes.
# For F3 coefficients are represented by disjoint positive and negative masks.
def plus(a,b):
    x,y=a;u,v=b
    return ((x&~(u|v))|(u&~(x|y))|(y&v),
            (y&~(u|v))|(v&~(x|y))|(x&u))
def minus(a,b):return plus(a,(b[1],b[0]))
def encode(ids,signs,p):
    vals=np.bincount(ids[signs>0],minlength=len(sz))-np.bincount(ids[signs<0],minlength=len(sz))
    vals%=p
    def bits(v):return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
    return bits(vals==1),bits(vals==2) if p==3 else 0
def bitvec(v):return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def test(p,c,limit):
    es=action(p,c)
    HH=unions(es);oid=canon(HH)
    # Each graph-isomorphism class has precisely one global Newton coefficient.
    # We need at most one p-fixed representative per class, regardless of
    # nonconjugate local automorphisms. Swapping the signs of an entire row
    # is immaterial, hence signs below are just (-1)^|H|, also for p=2.
    _,idx=np.unique(oid,return_index=True)
    idx=sorted((int(i) for i in idx if wt[oid[i]]>D),
               key=lambda i:(i.bit_count(),wt[oid[i]]))
    signs=np.array([(-1)**int(v).bit_count() for v in HH],dtype=np.int8)
    pools=[{} for _ in known];bad=[None]*len(known)
    fixed=[(bitvec(v>=0),bitvec(v==1)) for v in known]
    rhs=1<<len(sz)
    tick=monotonic();done=subs=0
    for i in idx:
        if monotonic()-tick>limit or all(v is not None for v in bad):break
        sub=unions([1<<j for j in range(len(es)) if i>>j&1])
        a,b=encode(oid[sub],signs[sub],p);subs+=len(sub);done+=1
        for h,(fm,ones) in enumerate(fixed):
            if bad[h] is not None:continue
            val=((a&ones).bit_count()-(b&ones).bit_count())%p
            x,y=a&~fm,b&~fm
            if val==1:x|=rhs
            if val==2:y|=rhs
            while x|y:
                bit=((x|y)&-(x|y))
                if bit==rhs:
                    bad[h]=(done,int(oid[i]),wt[oid[i]].item())
                    break
                piv=pools[h].get(bit)
                if piv is None:
                    pools[h][bit]=(x,y) if x&bit else (y,x)
                    break
                if p==2:x^=piv[0]
                elif x&bit:x,y=minus((x,y),piv)
                else:x,y=plus((x,y),piv)
    print("p,cycles",p,c,"rows",done,"of",len(idx),"submasks",subs,
          "ranks",[len(t) for t in pools],"contradictions",bad,
          "seconds",round(monotonic()-tick,2),flush=True)
for p,c in ((3,2),(2,4),(2,3),(3,1),(2,2),(2,1)):
    test(p,c,32)
```
