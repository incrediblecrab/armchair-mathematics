```python
from itertools import permutations, combinations, product
from math import comb, gcd, isqrt
from functools import reduce
from collections import Counter
from time import monotonic
import networkx as nx
import numpy as np

# At D=9 there is substantially more information than the shell congruences.
# On graphs fixed by a p-cycle (p=5,7), the integer Newton expansion mod p
# retains only invariant monomials. Fix all edges between the fixed vertices.
# In the variables for the p-edge orbits the restriction is therefore affine
# over F_p, since 2p>D. A Boolean-valued affine polynomial over F_p, p>2,
# is constant or a signed dictator: two nonzero increments from value 0
# would both be +1 and would give 2 (likewise from 1).
#
# For p=7 the normalizer cycles the three internal distance classes, leaving
# only the spoke orbit eligible. For p=5 the two internal classes are swapped.
# Among the three spoke orbits only a spoke to a vertex distinguished by the
# 3-vertex fringe graph is eligible. Empty/complete fringes have no such vertex.
# Consequently the orbit bits of ALL 5- and 7-cycle-fixed graphs are prescribed
# by eight bits on graphs or complements with <=3 edges.

def ei(i,j):
    a,b=sorted((i,j))
    return b*(b-1)//2+a
edges=lambda m:[(i,j) for j in range(m) for i in range(j)]
def inventory():
    gs=[g for g in nx.graph_atlas_g() if len(g)==7]
    parent=np.array([sum(1<<ei(i,j) for i,j in g.edges()) for g in gs],np.int32)
    perms=np.array(list(permutations(range(7))),np.int32)
    pe=np.array([[1<<ei(p[i],p[j]) for i,j in edges(7)] for p in perms],np.int32)
    inv=np.argsort(perms,axis=1)
    back=np.zeros((5040,128),np.uint8)
    for s in range(1,128):
        b=s&-s
        back[:,s]=back[:,s-b] | (1<<inv[:,b.bit_length()-1])
    ci=np.full(1<<21,-1,np.int16)
    pi=np.zeros(1<<21,np.int16)
    seq=np.arange(5040,dtype=np.int16)
    stars=np.zeros((len(gs),128),np.uint8)
    sz=np.zeros(len(gs),np.int32)
    for g,M in enumerate(parent):
        ix=[i for i in range(21) if (M>>i)&1]
        images=np.bitwise_or.reduce(pe[:,ix],axis=1,initial=0)
        aut=np.flatnonzero(images==M)
        sz[g]=5040//len(aut)
        ci[images],pi[images]=g,seq
        stars[g]=back[aut].min(axis=0)
    assert np.all(ci>=0)
    def canon(H):
        H=np.asarray(H,dtype=np.int32)
        key=np.full(len(H),2**30,np.int32)
        for r in range(8):
            def sw(i):return 7 if i==r else r if i==7 else i
            M=np.zeros_like(H)
            for t,(i,j) in enumerate(edges(8)):
                M|=((H>>t)&1)<<ei(sw(i),sw(j))
            lo,hi=M&((1<<21)-1),M>>21
            g=ci[lo].astype(np.int32)
            key=np.minimum(key,128*g+stars[g,back[pi[lo],hi]])
        return key
    H=((np.arange(128,dtype=np.int32)[None,:]<<21)|parent[:,None]).ravel()
    keys,idx=np.unique(canon(H),return_inverse=True)
    sizes=np.zeros(len(keys),np.int64)
    np.add.at(sizes,idx,np.repeat(sz,128))
    assert len(keys)==12346 and sum(map(int,sizes))==1<<28
    reps=parent[keys//128]|((keys%128)<<21)
    return canon,{int(k):(int(h).bit_count(),int(v)) for k,h,v in zip(keys,reps,sizes)}

canon,inv=inventory()
def mask(E):return sum(1<<ei(i,j) for i,j in E)
# A_s is b on the s-edge fringe alone. B_s is b when every p-orbit
# is present, leaving the complement of the fringe as the only missing edges.
# Indices 0..3 mean A_s; 4..7 mean B_s. In particular A0,B3 are
# the bits on the empty and complete 8-vertex graphs.
queries=[]
for p in (5,7):
    fringe=edges(8-p)
    for F in range(1<<len(fringe)):
        fe=[(p+i,p+j) for a,(i,j) in enumerate(fringe) if F>>a&1]
        s=len(fe)
        big=[mask({tuple(sorted((i,(i+d)%p))) for i in range(p)})
             for d in range(1,(p+1)//2)]
        big += [mask([(i,v) for i in range(p)]) for v in range(p,8)]
        if p==7:
            ix=len(big)-1
        elif s in (1,2):
            v=next(v for v in range(5,8) if sum(v in e for e in fe)==(0 if s==1 else 2))
            ix=2+v-5
        else: ix=None
        assert len(big)*p+len(fringe)==28
        for u in range(1<<len(big)):
            H=mask(fe)|sum(b for j,b in enumerate(big) if u>>j&1)
            if p==7: i=7 if u>>ix&1 else 0
            else: i=4+s if ix is not None and u>>ix&1 else s
            queries.append((H,i))
qkeys=list(map(int,canon([h for h,i in queries])))
pinned=set(qkeys)
print("cycle-fixed orbits",len(pinned),
      "pinned labeled graphs",sum(inv[k][1] for k in pinned),flush=True)

n,D=28,9
N=[comb(n,k) for k in range(n+1)]
w=[1+n-2*k for k in range(n+1)]
U=sum(a*abs(b) for a,b in zip(N,w))
T=isqrt(D<<(2*n))+1
budget=U-T
# All remaining orbit bits are relaxed to independent shell choices. Compute
# their exact (gcd-compressed) bounded subset-sum domains once for all pins.
free=[Counter() for _ in N]
for key,(k,v) in inv.items():
    if key not in pinned:free[k][v]+=1
g=[]; dom=[]; vals={}
for k,c in enumerate(free):
    gg=reduce(gcd,c,0) or 1
    bits=1
    for v,m in c.items():
        step=1
        while m:
            h=min(m,step)
            bits|=bits<<(h*(v//gg))
            m-=h;step*=2
    g.append(gg)
    arr=np.unpackbits(np.frombuffer(bits.to_bytes((bits.bit_length()+7)//8,"little"),
                                    dtype=np.uint8),bitorder="little")[:bits.bit_length()]
    dom.append(arr)
    if min(k,n-k)<5:vals[k]=gg*np.flatnonzero(arr)
print("free orbit gcd",g,flush=True)

ks=np.arange(5,24)
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def side(right,base):
    rows=[]
    for i in range(5):
        k=n-i if right else i
        L=base[k]+vals[k]
        loss=2*abs(w[k])*(L if right else N[k]-L)
        rows.append(L[loss<=budget])
    if not all(map(len,rows)):return np.empty((0,21),dtype=np.int64)
    X=np.stack(np.meshgrid(*rows,indexing='ij'),axis=-1).reshape(-1,5)
    ww=np.abs(np.array(w[-5:][::-1] if right else w[:5]))
    loss=2*((X if right else np.array(N[:5])-X)@ww)
    X=X[loss<=budget].copy()
    loss=loss[loss<=budget]
    for i in range(5):
        for j in range(i):
            X[:,i]-=X[:,j]*C(n-D,i-j)
    mom=X@np.array([1+D-2*(D-j if right else j) for j in range(5)])
    H=X@np.array([[C(n-D,(n-k if right else k)-j) for k in ks] for j in range(5)])
    return np.column_stack((loss,mom,H))

def search(flags,base):
    A,B=side(False,base),side(True,base)
    if not len(A) or not len(B):return 0,0,None
    mm=np.array(g)[ks]
    off=np.array(base)[ks]
    # Group by simultaneous congruences before cross-joining endpoint choices.
    # No hash collisions: unique on the actual residue rows.
    tags=np.vstack(((off-A[:,2:])%mm,B[:,2:]%mm))
    _,tid=np.unique(tags,axis=0,return_inverse=True)
    ia,ib=tid[:len(A)],tid[len(A):]
    ao=np.argsort(ia);bo=np.argsort(ib)
    au,ast,ac=np.unique(ia[ao],return_index=True,return_counts=True)
    bu,bst,bc=np.unique(ib[bo],return_index=True,return_counts=True)
    common,ii,jj=np.intersect1d(au,bu,return_indices=True)
    pairs=hits=0;best=None
    for i,j in zip(ii,jj):
        a=A[ao[ast[i]:ast[i]+ac[i]]]
        b=B[bo[bst[j]:bst[j]+bc[j]]]
        # Objective and cumulative threshold loss are exact int64 here.
        for aa in a:
            num=((aa[1]+b[:,1])<<(n-D+1))-(1<<n)
            ix=np.flatnonzero((num>=T)&(aa[0]+b[:,0]<=budget))
            pairs+=len(ix)
            for col in (9,0,18,1,17,2,16,3,15,4,14,5,13,6,12,7,11,8,10):
                if not len(ix):break
                k=int(ks[col])
                y=(aa[2+col]+b[ix,2+col]-off[col])//mm[col]
                ok=(0<=y)&(y<len(dom[k]))
                ix=ix[ok][dom[k][y[ok]].astype(bool)]
            hits+=len(ix)
            if len(ix):
                t=ix[np.argmax(num[ix])]
                if best is None or num[t]>best[0]:
                    best=int(num[t]),tuple(flags),(aa[2:]+b[t,2:]).tolist()
    return pairs,hits,best

t=monotonic()
patterns=pairs=hits=0; best=None
for flags in product(range(2),repeat=8):
    if flags[0]!=flags[4] or flags[3]!=flags[7]:continue
    assignment={}
    for key,(_,i) in zip(qkeys,queries):
        if key in assignment and assignment[key]!=flags[i]:break
        assignment[key]=flags[i]
    else:
        patterns+=1
        base=[0]*29
        for key,b in assignment.items():
            k,v=inv[key];base[k]+=v*b
        pp,hh,bb=search(flags,base)
        pairs+=pp;hits+=hh
        if bb is not None and (best is None or bb[0]>best[0]):best=bb
print("D=9 consistent pin patterns",patterns,"objective+congruence pairs",pairs,
      "exact shell and pin witnesses",hits,"best",best,
      "seconds",round(monotonic()-t,2),flush=True)
```
