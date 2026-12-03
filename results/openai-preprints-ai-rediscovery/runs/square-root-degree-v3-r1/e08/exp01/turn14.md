```python
from math import comb, prod
from collections import Counter, defaultdict
from itertools import permutations, product
from time import monotonic
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix

# For D=15, cubic coefficients in the five 5-edge variables have cost
# exactly 15. Their ENTIRE mod-5 tensor must be independent of the fringe.
# Join on that tensor instead of trying 34*596*596*34 combinations.
# Also lift the Sylow-2 restrictions to modulus 8, without a SAT timeout:
# after choosing the 20 bits with v2(orbit size)<=1, the equations in
# the next 54 bits are affine over F2 by orbit-incidence double counting.
tic=monotonic()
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
    sz8=np.zeros(len(keys),np.int64);np.add.at(sz8,idx,np.repeat(sz,128))
    reps=par[keys//128]|((keys%128)<<21)
    assert sum(map(int,sz8))==1<<28 and len(keys)==12346
    return lambda v:np.searchsorted(keys,canon(v)),sz8,reps
canon,sz,reps=inventory()
wt=np.array([int(h).bit_count() for h in reps])
t=np.array([(int(s)&-int(s)).bit_length()-1 for s in sz])
ids={}
for p in (5,7):
    big=[mask({tuple(sorted((i,(i+d)%p))) for i in range(p)}) for d in range(1,(p+1)//2)]
    big += [mask([(i,v) for i in range(p)]) for v in range(p,8)]
    small=[1<<eid(i+p,j+p) for i,j in edges(8-p)]
    ids[p]=np.array([canon(f|unions(big)) for f in unions(small)])
pin=np.unique(np.r_[ids[5].ravel(),ids[7].ravel()])
assert len(pin)==64
ids={p:np.searchsorted(pin,v) for p,v in ids.items()}
def mob(v):
    a=np.asarray(v,dtype=np.int64).copy()
    for j in range((a.shape[-1]-1).bit_length()):
        q=1<<j;z=a.reshape(-1,2*q)
        z[:,q:]-=z[:,:q]
    return a
def choices(p,D,s):
    rows=ids[p];row=rows[(1<<s)-1];d=sorted(set(map(int,row)))
    dm=sum(1<<k for k in d)
    lo=[u for u in range(len(row)) if p*u.bit_count()<=D]
    keys=sorted(set(map(int,row[lo])))
    A=np.zeros((len(keys),len(row)),np.int64)
    for j,k in enumerate(keys):
        v=mob([int(u in lo and row[u]==k) for u in range(len(row))])
        A[j]=[sum(v[h] for h in lo if h&u==h) for u in range(len(row))]
    first={k:list(row).index(k) for k in d}
    repsidx=[first[int(i)] for i in row]
    # At D=13 there are no mixed constraints; at D=15 the cubic tensor
    # must be unchanged under EVERY permutation of the 3 fringe vertices.
    high=[u for u in lo if p==5 and D==15 and u.bit_count()==3]
    out=[]
    for start in range(0,1<<len(keys),4096):
        x=np.arange(start,min(start+4096,1<<len(keys)),dtype=np.int64)
        Z=((x[:,None]>>np.arange(len(keys)))&1)@A%p
        ok=(Z<=1).all(axis=1)&(Z==Z[:,repsidx]).all(axis=1)
        for z in Z[ok]:
            b=sum(1<<k for k in d if z[first[k]])
            top=tuple(map(int,mob(z)[high]%p)) if high else ()
            if high:
                if any(tuple(map(int,mob([b>>int(k)&1 for k in rr])[high]%p))!=top
                       for f,rr in enumerate(rows) if f.bit_count()==s):continue
            sig=tuple(comb(len(rows).bit_length()-1,s)*sum(int(z[u]) for u in range(len(row))
                       if u.bit_count()==j)%p for j in range((len(row)-1).bit_length()+1))
            out.append((b,top,sig))
    return dm,out

lev=[np.flatnonzero(wt==k) for k in range(29)]
down=[None]
for k in range(1,29):
    h=reps[lev[k]]
    i,j=np.nonzero(((h[:,None]>>np.arange(28))&1))
    v=canon(h[i]^(1<<j));J=np.searchsorted(lev[k-1],v)
    assert np.all(lev[k-1][J]==v)
    down.append(csr_matrix((np.ones(len(i),np.int64),(i,J)),shape=(len(h),len(lev[k-1]))))
comp=canon(((1<<28)-1)^reps)
act=np.concatenate([np.flatnonzero(t==q) for q in range(3)])
pos=np.full(len(sz),-1,int);pos[act]=np.arange(len(act))
I=np.zeros((len(act),len(act)),np.int64)
for k0 in range(29):
    cs=lev[k0][t[lev[k0]]<=2]
    if not len(cs):continue
    V=np.zeros((len(lev[k0]),len(cs)),np.int64)
    V[np.searchsorted(lev[k0],cs),np.arange(len(cs))]=1
    for k in range(k0,29):
        if k>k0:
            V=down[k]@V
            assert np.all(V%(k-k0)==0)
            V//=k-k0
        u=np.flatnonzero(t[lev[k]]<=2)
        I[np.ix_(pos[lev[k][u]],pos[cs])]=V[u]
shared=[(int(pos[k]),j) for j,k in enumerate(pin) if pos[k]>=0]
sc=sum(1<<j for i,j in shared)
assert len(act)==74 and len(shared)<=24

def projections(D):
    # R is the signed Newton equation multiplied by the ORBIT SIZE of
    # its upper graph. All entries in column H are divisible by 2^t_H.
    ii=np.flatnonzero(wt[act]>D)
    R=I[ii]*(1-2*(wt[act]%2))*sz[act[ii],None]
    R=np.vstack((R,R[:,pos[comp[act]]]))%8
    assert np.all(R%(1<<t[act][None,:])==0)
    # First two strata together have only 20 variables.
    low=[]
    for a in range(0,1<<20,8192):
        v=np.arange(a,a+8192,dtype=np.int64)
        x=(v[:,None]>>np.arange(20))&1
        good=((x@R[:,:20].T)%4==0).all(axis=1)
        low.extend(map(int,v[good]))
    # Eliminate every unshared new bit. Remaining constraints are linear
    # in the shared new bits and the carries supplied by lower strata.
    new=[u for u,j in shared if u>=20]
    non=[u for u in range(20,74) if u not in new]
    def bitmap(v):return sum(int(b)<<i for i,b in enumerate(v))
    piv={};checks=[]
    for i,row in enumerate(R):
        a,b,c=bitmap(row[non]//4),bitmap(row[new]//4),1<<i
        while a:
            v=a&-a
            if v not in piv:
                piv[v]=(a,b,c);break
            x,y,z=piv[v];a^=x;b^=y;c^=z
        else:checks.append((b,c))
    # Enumerate 2^#shared-new projected bits, NOT 2^54.
    expected=defaultdict(list)
    for y in range(1<<len(new)):
        expected[bitmap((b&y).bit_count()%2 for b,c in checks)].append(y)
    allowed=set();ext=0
    for v in low:
        x=(v>>np.arange(20))&1
        h=R[:,:20]@x
        assert np.all(h%4==0)
        rhs=bitmap(h//4%2)
        signature=bitmap((c&rhs).bit_count()%2 for b,c in checks)
        fixed=sum((v>>i&1)<<j for i,j in shared if i<20)
        for y in expected.get(signature,()):
            b=fixed|sum((y>>new.index(i)&1)<<j for i,j in shared if i>=20)
            allowed.add(b);ext+=1
    print("D",D,"shared v2<=2 bits",len(shared),"mod4 low assignments",len(low),
          "lifted (low assignment,shared-new assignment) count",ext,
          "allowed distinct projections",len(allowed),flush=True)
    return allowed

for D in (13,15):
    allowed=projections(D)
    fs=[choices(5,D,s) for s in range(4)]
    d7,seven=choices(7,D,0)
    assert all(not(d&e) for j,(d,_) in enumerate(fs) for e,_ in fs[:j])
    tops=sorted({t for b,t,sig in fs[0][1]})
    total=remain=0;cosets=set();precosets=set()
    bytop=Counter();posttop=Counter();specific=None
    for b7,_,s7 in seven:
        for top in tops:
            groups=[[v for v in vs if v[1]==top and not((v[0]^b7)&d&d7)] for d,vs in fs]
            if not all(groups):continue
            # Group equal projected pin assignments and shell signatures.
            # The number of possibilities factors by fringe size.
            cc=[Counter((b&sc,sig) for b,t,sig in vs) for vs in groups]
            for a,b,c,d in product(*(v.items() for v in cc)):
                sig=(s7,a[0][1],b[0][1],c[0][1],d[0][1])
                z=(b7&sc)|a[0][0]|b[0][0]|c[0][0]|d[0][0]
                v=a[1]*b[1]*c[1]*d[1]
                total+=v;bytop[any(top)]+=v;precosets.add(sig)
                if z not in allowed:continue
                remain+=v;posttop[any(top)]+=v;cosets.add(sig)
                if specific is None and any(top):specific=top
    assert D!=13 or total==14400
    print("D",D,"joint C5,C7 patterns",total,"of which cubic tensor nonzero",bytop[True],
          "shell-residue cosets",len(precosets),"after mod8 extension",remain,
          "of which cubic tensor nonzero",posttop[True],"remaining cosets",len(cosets),
          "example surviving nonzero tensor",specific,"seconds",round(monotonic()-tic,2),flush=True)
```
