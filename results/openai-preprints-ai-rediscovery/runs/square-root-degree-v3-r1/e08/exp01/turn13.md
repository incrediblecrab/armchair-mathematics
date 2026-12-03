```python
from math import comb, gcd, lcm, prod
from collections import Counter
from functools import reduce
from itertools import permutations
from time import monotonic
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog

# Test the remaining D=13 shell+pin witness by nonradial slice interpolation.
# Choose t disjoint PAIRS of edge variables and put h(H)=prod(x_a-x_b).
# For a Newton monomial x_J, the generating function of x_J*h over H
# is zero unless J contains exactly one edge of every pair. In that case
# it is h(J)*z^|J|*(1+z)^(28-|J|-t). Average h over vertex permutations.
# Consequently F_k=sum_{|H|=k} b(H)h(H), divided by C(28-2t,k-t),
# must be a polynomial of degree <=D-t for t<=k<=28-t.
#
# Couple MANY such interpolations: every one must use the SAME orbit
# allocation on each shell. Search for a separating linear combination.
# Certify any separation by integer arithmetic and exact fractional
# knapsack with the given pinned bits and shell masses. LP status or
# floating-point signs alone never reject a witness.
n,D=28,13
flags=0x8c16a82ffb05f87e
L=[0,28,168,1260,12985,85008,366940,1175644,3042522,6700680,12853554,
   21392952,30099279,34387472,30306720,19141304,7486556,1104348,11844,
   658140,748503,350976,70420,1260,490,1120,210,0,1]
tick=monotonic()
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
    sizes=np.zeros(len(keys),np.int64);np.add.at(sizes,idx,np.repeat(sz,128))
    assert len(keys)==12346 and sum(map(int,sizes))==1<<28
    reps=par[keys//128]|((keys%128)<<21)
    wt=np.array([int(h).bit_count() for h in reps])
    return lambda v:np.searchsorted(keys,canon(v)),sizes,wt,reps
canon,sz,wt,reps=inventory()
lev=[np.flatnonzero(wt==k) for k in range(29)]
down=[None]
for k in range(1,29):
    h=reps[lev[k]]
    i,j=np.nonzero(((h[:,None]>>np.arange(28))&1))
    v=canon(h[i]^(1<<j));J=np.searchsorted(lev[k-1],v)
    assert np.all(lev[k-1][J]==v)
    down.append(csr_matrix((np.ones(len(i),np.int64),(i,J)),
                           shape=(len(h),len(lev[k-1]))))
def action(p):
    perm=[(i+1)%p if i<p else i for i in range(8)]
    rem=set(range(28));out=[]
    while rem:
        j=min(rem);h=0
        while j in rem:
            h|=1<<j;rem.remove(j)
            a,b=E[j];j=eid(perm[a],perm[b])
        out.append(h)
    return out
pin=np.unique(np.r_[canon(unions(action(5))),canon(unions(action(7)))])
known=np.full(len(sz),-1,np.int8);known[pin]=[flags>>i&1 for i in range(64)]
for k,idx in enumerate(lev):
    free=idx[known[idx]<0];target=L[k]-int(sz[idx[known[idx]==1]].sum())
    if not len(free):
        assert target==0
        continue
    tot=int(sz[free].sum());flip=int(target>tot-target);target=min(target,tot-target)
    c=Counter(map(int,sz[free]));g=reduce(gcd,c)
    assert target%g==0
    cap=target//g;cut=(1<<(cap+1))-1
    for v in c:
        bits=1
        for s,m in c.items():
            m-=int(s==v);u=1
            while m:
                h=min(u,m);shift=h*(s//g)
                if shift<=cap:bits=(bits|bits<<shift)&cut
                m-=h;u*=2
        a=bits>>cap&1;b=cap>=v//g and bits>>(cap-v//g)&1
        assert a or b
        if not (a and b):known[free[sz[free]==v]]=flip^int(b)
print("fixed bits",int((known>=0).sum()),flush=True)
rng=np.random.default_rng(8631)
harm={}
for t in range(2,12):
    # Pick independent integer directions in each invariant harmonic space.
    # An inaccurate rank decision here only omits valid tests.
    want=min(len(lev[t])-len(lev[t-1]),12)
    vv=[];qq=[]
    signs=np.array([(-1)**i.bit_count() for i in range(1<<t)],np.int64)
    for _ in range(12*want+50):
        pair=rng.choice(28,2*t,replace=False).reshape(t,2)
        A=np.array([sum(1<<int(i) for i in pair[:,0])],np.int32)
        for a,b in pair:A=np.r_[A,A^((1<<int(a))|(1<<int(b)))]
        ix=np.searchsorted(lev[t],canon(A))
        v=np.zeros(len(lev[t]),np.int64);np.add.at(v,ix,signs)
        v*=40320//sz[lev[t]]
        if not v.any():continue
        g=reduce(gcd,map(int,v));v//=g
        z=v.astype(float)
        for q in qq:z-=q*(q@z)
        if np.linalg.norm(z)<1e-8*np.linalg.norm(v):continue
        vv.append(v);qq.append(z/np.linalg.norm(z))
        if len(vv)==want:break
    if not vv:continue
    M=np.zeros((len(sz),len(vv)),np.int64);M[lev[t]]=np.column_stack(vv)
    for k in range(t+1,n-t+1):
        a=down[k]@M[lev[k-1]]
        assert np.all(a%(k-t)==0)
        M[lev[k]]=a//(k-t)
    assert np.max(np.abs(M))<=40320
    harm[t]=M.T

def integer_row(t,h,ks):
    # A divided difference of order D-t+1 of F_k/C(n-2t,k-t) is zero.
    assert len(ks)==D-t+2 and len(set(ks))==len(ks)
    ds=[comb(n-2*t,k-t)*prod(k-i for i in ks if i!=k) for k in ks]
    den=lcm(*map(abs,ds))
    a=[den//d for d in ds]
    g=reduce(gcd,a);return tuple((k,x//g) for k,x in zip(ks,a))

# Physical variables are labeled masses assigned to each orbit (not bits).
# Grouping equal columns exactly inside each shell accelerates the LP. Rows
# in the floating phase are infinity-normalized; preserve their integer recipe.
def test(tmax,dirs):
    hh=[];recipes=[];rows=[]
    for t,M in harm.items():
        if t>tmax:continue
        length=D-t+2
        for h in M[:dirs]:
            hi=len(hh);hh.append(h)
            for k in range(t,n-t-length+2):
                r=integer_row(t,h,list(range(k,k+length)))
                # Make row normalization explicit for later dual certification.
                z=np.zeros(len(sz),np.int64)
                for i,a in r:
                    assert abs(a)*int(np.max(np.abs(h[lev[i]])))<2**62
                    z[lev[i]]=a*h[lev[i]]
                norm=int(np.abs(z)@sz)
                assert norm>0
                recipes.append((hi,r,norm));rows.append(z.astype(float)/norm)
    M=np.array(rows)
    remain=[];caps=[];offset=M[:,known==1]@sz[known==1].astype(float)
    cols=[];eqs=[];rhs=[]
    for k,ix in enumerate(lev):
        ix=ix[known[ix]<0]
        if not len(ix):continue
        # Identical harmonic vectors give identical values in EVERY test.
        sig=np.array([h[ix] for h in hh]).T
        _,p,ind=np.unique(sig,axis=0,return_index=True,return_inverse=True)
        s=np.bincount(ind,weights=sz[ix]).astype(np.int64)
        ids=ix[p];start=len(caps);caps.extend(s)
        cols.append(M[:,ids]*s)
        eqs.append((start,start+len(s),s))
        rhs.append(L[k]-int(sz[lev[k][known[lev[k]]==1]].sum()))
    C=np.hstack(cols);caps=np.array(caps)
    em=np.zeros((len(eqs),len(caps)))
    for i,(l,u,s) in enumerate(eqs):
        em[i,l:u]=s/s.sum();rhs[i]/=float(s.sum())
    # Find separating multipliers by a row-generation LP. The support
    # maximizer for any multipliers is exact fractional knapsack per shell.
    # With many columns use the primal phase-I model, which exposes the
    # same multipliers. Known masses are included in offset.
    from scipy.sparse import bmat, eye, vstack
    Aeq=bmat([[csr_matrix(em),None,None],[csr_matrix(C),eye(len(M)),-eye(len(M))]],format="csc")
    res=linprog(np.r_[np.zeros(len(caps)),np.ones(2*len(M))],A_eq=Aeq,
                b_eq=np.r_[rhs,-offset],bounds=[(0,1)]*len(caps)+[(0,None)]*(2*len(M)),
                method="highs-ds",options={"time_limit":34.0})
    print("order cap,dirs",tmax,dirs,"rows",len(M),"free columns",len(caps),
          "status",res.status,"objective",res.fun,"seconds",round(monotonic()-tick,2),flush=True)
    if not res.success or res.fun<1e-9:return False
    lam=res.eqlin.marginals[len(eqs):]
    for power in (44,66,88):
        weights=[int(round(x*(2**power)/norm)) for x,(_,_,norm) in zip(lam,recipes)]
        # Reconstruct a linear functional which is EXACTLY zero if deg <=13.
        # Fractional LP multipliers never enter the following bound.
        vals=[0]*len(sz)
        for v,(j,r,_) in zip(weights,recipes):
            if not v:continue
            for k,a in r:
                c=v*a;h=hh[j]
                for i in lev[k]:vals[i]+=c*int(h[i])
        def extrem(rev):
            total=0
            for k,ii in enumerate(lev):
                left=L[k];free=[]
                for i in ii:
                    if known[i]==1:
                        total+=int(sz[i])*vals[i];left-=int(sz[i])
                    elif known[i]<0:free.append(i)
                for i in sorted(free,key=vals.__getitem__,reverse=rev):
                    if not left:break
                    take=min(left,int(sz[i]));left-=take;total+=take*vals[i]
                assert left==0
            return total
        a,b=extrem(False),extrem(True)
        if a>0 or b<0:
            print("EXACT separating interval",a,b,"multiplier precision",power,
                  "nonzero multipliers",sum(v!=0 for v in weights),flush=True)
            return True
    return False

for tmax,dirs in ((2,1),(3,3),(4,6),(5,8),(7,6),(10,4)):
    if test(tmax,dirs):break
```
