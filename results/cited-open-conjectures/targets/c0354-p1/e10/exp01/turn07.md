```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import Counter
import numpy as np
import time, zlib, base64

start=time.monotonic()
def C(n,k): return comb(n,k) if 0<=k<=n else 0
@cache
def L(n,k): return sum(C(n,i) for i in range(k+1))
@cache
def kat(n,t):
    if t<=0: return 1<<n
    if t>n: return 0
    r=(n-t)//2
    return (1<<(n-t-2*r))*L(t+2*r,r)
@cache
def smaller(n,p,q):
    p=max(p,0); q=max(q,0)
    if n<p+q: return 0
    if not p or not q: return kat(n,max(p,q))
    assert n-p-q<=11
    return max(kat(i,p)*kat(n-i,q) for i in range(p,n-q+1))

# Work with only the zero-sextic type graph. For every fixed pattern T
# on an ordered subset I of middle coordinates, let z=max(2P_T(j)-j).
# T can be shifted left to a pattern T' of the same size meeting T in
# exactly z: take the earliest |T| positions among its complement and
# the first z ones. This is a valid simultaneous reduction for both
# intersection and union; the number of common zeros is |I|-2|T|+z.
# The resulting section has smaller slack unless T is an initial segment.
# Pairwise prefix compatibility licenses taking left shifts even if an
# anchor container itself is not closed under shifts.
layers=[(a,b) for a in range(6) for b in range(6-a)]
H=np.array([8192,3172,1588,598,158,26,3172,968,370,112,22,
            1588,370,98,18,598,112,18,158,22,26],dtype=np.int64)
def rankcap(a,b,k):
    t=max(2*a,2*k-13+2*b)
    if t>k: return 0
    if t<=max(0,2*k-13): return C(13,k)
    return max(sum(C(t+2*i,j)*C(13-t-2*i,k-j) for j in range(t+i,k+1))
               for i in range(min(k-t,(13-t)//2)+1))
G=np.array([[rankcap(a,b,k) for k in range(14)] for a,b in layers])
J=np.arange(14,dtype=np.int16)
s0=np.arange(8192,dtype=np.int32)
pr=np.array([[(s&((1<<j)-1)).bit_count() for j in range(14)] for s in range(8192)],
            dtype=np.int16)
ks=pr[:,-1]; peak=(2*pr-J).max(axis=1)
ss=[]; ids=[]
for i,(a,b) in enumerate(layers):
    ix=np.flatnonzero(peak>=np.maximum(2*a,2*ks+2*b-13))
    ss.extend(ix); ids.extend([i]*len(ix))
S=np.array(ss); ids=np.array(ids)
A,D=np.array(layers,dtype=np.int16)[ids].T
P=pr[S].T.copy(); K=P[-1]; Z=13-J[:,None]-K+P
cell=14*ids+K
roots=[]
for U in range(6):
    for V in range(6):
        base=(A<=U)&(D<=V)&(K>=A+U)&(K<=13-D-V)
        for jj in np.unique(K[base&(A==U)]):
            j=int(jj)
            m=base&((A<U)|(K>=j))&(P[j]>=A+U)&(Z[j]>=D)
            for ll in np.unique(K[m&(D==V)]):
                ell=int(ll)
                ok=m&((D<V)|(K<=ell))&(P[ell]>=A)&(Z[ell]>=D+V)
                if not ((ok&(A==U)&(K==j)).any() and (ok&(D==V)&(K==ell)).any()):
                    continue
                count=np.bincount(cell[ok],minlength=294).reshape(-1,14)
                cap=np.minimum(H,np.minimum(G,count).sum(axis=1))
                # Separate one-sided containers are essential for valid
                # Harris bounds. Do not take the up/down closure of the
                # raw two-sided container and assume it is intersecting.
                # Min rank j was for a=U at any b; max rank ell for b=V.
                ac=np.full(8192,-1,dtype=np.int16)
                bc=np.full(8192,-1,dtype=np.int16)
                for a in range(U+1):
                    allow=((peak>=2*a)&(ks>=a+U)&(pr[:,j]>=a+U)&(pr[:,ell]>=a))
                    if a==U: allow&=(ks>=j)
                    ac[allow]=a
                for b in range(V+1):
                    allow=((peak>=2*ks+2*b-13)&(ks<=13-b-V)&
                           (13-j-ks+pr[:,j]>=b)&(13-ell-ks+pr[:,ell]>=b+V))
                    if b==V: allow&=(ks<=ell)
                    bc[allow]=b
                assert np.all(ac[S[ok]]>=A[ok]) and np.all(bc[S[ok]]>=D[ok])
                roots.append(((U,V,j,ell),cap,ac,bc))
assert len(roots)==1329

# Each bit order is a full binary section tree. At a node take the
# minimum of the two-child sum, the smaller-slack benchmark if applicable,
# and the Harris bound for increasing/decreasing closures. These closures
# are on p+d' and q+d' coordinates respectively, sharing d' free middle
# bits. Katona and the anchor envelopes both bound their sizes.
orders=[
    (0,12,1,11,2,10,3,9,4,8,5,7,6),
    (6,5,7,4,8,3,9,2,10,1,11,0,12),
    tuple(range(13)),tuple(range(12,-1,-1)),
    (2,10,3,9,4,8,5,7,1,11,0,12,6),
    (3,4,5,6,7,8,9,2,10,1,11,0,12),
    (9,8,7,6,5,4,3,10,2,11,1,12,0),
    (1,3,5,7,9,11,0,2,4,6,8,10,12),
]
# A node's index is the pattern in bit-decision order, with the first
# decision in its most significant bit. Precompute signed deficiencies.
trees=[]
for order in orders:
    perm=sum(((s0>>b)&1)<<(12-i) for i,b in enumerate(order))
    rev=np.argsort(perm)
    levels=[]
    for depth in range(14):
        patterns=np.arange(1<<depth,dtype=np.int32)
        val=np.zeros_like(patterns); z=val.copy()
        for i in sorted(range(depth),key=lambda j:order[j]):
            val+=2*((patterns>>(depth-1-i))&1)-1
            np.maximum(z,val,out=z)
        c=z-val
        levels.append((z,c))
        if depth in (2,7,13):
            for t in range(0,len(z),max(1,len(z)//41)):
                word=[int((t>>(depth-1-i))&1) for i in sorted(range(depth),key=lambda j:order[j])]
                ones=[i for i,x in enumerate(word) if x]
                mate=sorted([i for i,x in enumerate(word) if not x]+ones[:int(z[t])])[:len(ones)]
                assert all(x<=y for x,y in zip(mate,ones))
                assert len(set(mate)&set(ones))==z[t] and depth-len(set(mate)|set(ones))==c[t]
    trees.append((rev,levels))

@cache
def parameter_tree(p,q,t):
    rev,levels=trees[t]; ret=[]
    for depth,(zz,cc) in enumerate(levels):
        rem=13-depth
        table={}
        for z,c in set(zip(zz.tolist(),cc.tolist())):
            x,y=max(0,p-z),max(0,q-c)
            n=p+q+rem
            b=smaller(n,x,y) if not x or not y or n-x-y<=11 else 2**60
            table[z,c]=(kat(p+rem,x),kat(q+rem,y),b)
        arr=np.array([table[x,y] for x,y in zip(zz,cc)],dtype=np.int64)
        ret.append(arr.T.copy())
    return ret

def section_bound(p,q,t,ac,bc):
    rev,_=trees[t]; pre=parameter_tree(p,q,t)
    lx=np.array([0]+[L(p,a) for a in range(6)],dtype=np.int64)
    ly=np.array([0]+[L(q,b) for b in range(6)],dtype=np.int64)
    fa=lx[ac[rev]+1]; fb=ly[bc[rev]+1]
    # The exact per-trace container also omits a+b=6 and higher.
    obj=fa*fb
    ar,br=ac[rev],bc[rev]
    for a in range(1,6):
        if a>p: break
        for b in range(6-a,6):
            if b<=q: obj-=C(p,a)*C(q,b)*((ar>=a)&(br>=b))
    for depth in range(12,-1,-1):
        fa=fa[::2]+fa[1::2]
        fb=fb[::2]+fb[1::2]
        obj=obj[::2]+obj[1::2]
        ca,cb,cm=pre[depth]
        # fa/fb are raw one-sided envelope sizes, NOT the sizes of
        # the two-sided section. The envelopes themselves are monotone.
        a=np.minimum(fa,ca); b=np.minimum(fb,cb)
        assert int(a.max())*int(b.max())<2**63
        obj=np.minimum(np.minimum(obj,cm),(a*b)>>(13-depth))
    return int(obj[0])

pairs=[(12,16),(9,12),(3,7),(6,8),(2,4),(3,4),(2,2),(4,5),(5,5),
       (6,6),(7,7),(3,3),(2,3),(3,5),(2,5),(4,4),(5,8),(7,9)]
proof=bytearray(); hist=Counter()
def vint(x):
    while x>=128: proof.append((x&127)|128); x>>=7
    proof.append(x)
for p,q in pairs:
    if time.monotonic()-start>250: break
    B=max(2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7))
    W=np.array([C(p,a)*C(q,b) for a,b in layers],dtype=np.int64)
    live=[(key,cp,ac,bc) for key,cp,ac,bc in roots
          if key[0]<=p and key[1]<=q and int(cp@W)>B]
    opened=[]; closed=0; mx=0; best_closed=0
    for key,cp,ac,bc in live:
        if time.monotonic()-start>267: break
        best=int(cp@W)
        for t in range(len(orders)):
            v=section_bound(p,q,t,ac,bc)
            best=min(best,v)
            if best<=B:
                for z in (p,q,*key,t): vint(z)
                hist[t]+=1; closed+=1; best_closed=max(best_closed,best)
                break
        else: opened.append((best,key))
        mx=max(mx,best)
    print("p,q,B,closed/total,unvisited,max certified,max upper;",
          p,q,B,closed,len(live),len(live)-closed-len(opened),best_closed,mx,
          "worst open:",sorted(opened,reverse=True)[:3],flush=True)

print("successful tree order counts:",sorted(hist.items()))
enc=base64.b85encode(zlib.compress(proof,9)).decode()
print("certificates: unsigned LEB128 (p,q,U,V,j,ell,order) records, zlib/base85:",enc)
```
