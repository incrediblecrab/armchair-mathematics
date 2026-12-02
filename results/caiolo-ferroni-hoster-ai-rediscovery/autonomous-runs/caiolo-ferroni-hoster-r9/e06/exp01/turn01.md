```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="wvaf_", dir=".")).resolve()
print("Work directory:", work, flush=True)
src = r'''
from itertools import permutations
from functools import lru_cache
from math import comb
import numpy as np

def masks(i):
    return [j for j in range(8) if (i >> j) & 1]

def wheel(a):
    parent = list(range(5))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    r = 0
    for j in masks(a):
        u,v = (4,j) if j<4 else (j-4,(j-3)%4)
        u,v = root(u),root(v)
        if u!=v:
            parent[u]=v
            r+=1
    return r

W = tuple(map(wheel,range(256)))
quart = [a for a in range(256) if a.bit_count()==4]
v0 = tuple((3<<(2*i)) | (3<<(2*j)) for j in range(4) for i in range(j) if (i,j)!=(2,3))
f0 = tuple(a for a in quart if np.bitwise_xor.reduce(masks(a))==0)

@lru_cache(None)
def orbits():
    pp = np.array(list(permutations(range(8))),dtype=np.uint8)
    img = np.zeros((len(pp),256),dtype=np.uint8)
    for i in range(8):
        img[:,1<<i:2<<i] = img[:,:1<<i] | (np.uint8(1)<<pp[:,i,None])
    wi = np.array(W)
    group = img[np.all(wi[img]==wi,axis=1)]
    def catalog(sets):
        rows, first = np.unique(np.sort(img[:,sets],axis=1),axis=0,return_index=True)
        keys = [tuple(map(int,row)) for row in rows]
        lookup = {k:i for i,k in enumerate(keys)}
        act = np.array([[lookup[tuple(sorted(g[row]))] for row in rows] for g in group])
        # Each witness maps actual labels to the canonical summand's labels.
        wit = [tuple(map(int,np.argsort(p))) for p in pp[first]]
        return keys,wit,act
    vk,vp,va=catalog(v0)
    fk,fp,fa=catalog(f0)
    seen=set()
    reps=[]
    for i in range(len(vk)):
        for j in range(len(fk)):
            if (i,j) in seen: continue
            orbit=set(zip(va[:,i].tolist(),fa[:,j].tolist()))
            seen.update(orbit)
            reps.append((i,j,len(orbit)))
    assert sum(o for i,j,o in reps)==len(vk)*len(fk)
    return vk,vp,fk,fp,reps,len(group)

def rho(i,j):
    vk,vp,fk,fp,_,_=orbits()
    v,f=set(vk[i]),set(fk[j])
    return tuple(W[a]+2*min(4,a.bit_count())-(a in v)-(a in f) for a in range(256))

@lru_cache(None)
def geom(n,I):
    inside=[h for h in range(n) if I>>h&1]
    outside=[h for h in range(n) if not I>>h&1]
    def embed(indices,base):
        v=np.array([0],dtype=np.int32)
        for h in indices:
            v=(v[:,None]+(base**(n-1-h) if base==3 else 2**h)*np.arange(base,dtype=np.int32)).ravel()
        return v
    sub=[0]
    for h in inside:
        sub+= [a+(1<<h) for a in sub]
    return np.array(sub),embed(inside,3),embed(outside,3),outside

@lru_cache(None)
def digit_sums(k):
    s=np.array([0],dtype=np.int8)
    for _ in range(k):
        s=(s[:,None]+np.arange(3,dtype=np.int8)).ravel()
    return s

def proper_groups(r):
    # Full-block set I and partial counts b. A flat requires the unique
    # maximal minimizing block set to be I, after forcing I into a minimizer.
    n=len(r).bit_length()-1
    allI=(1<<n)-1
    ranks={allI:np.array(r[-1],dtype=np.int8)}
    for I in range(allI-1,-1,-1):
        sub,ai,ao,ext=geom(n,I)
        shape=(3,)*len(ext)
        forced=np.full(shape,100,dtype=np.int8)
        for q,h in enumerate(ext):
            np.minimum(forced,np.expand_dims(ranks[I|1<<h],q),out=forced)
        sums=digit_sums(len(ext))
        base=r[I]+sums.reshape(shape)
        ranks[I]=np.minimum(forced,base)
        valid=(base<forced).ravel()
        if not np.any(valid): continue
        rr=tuple(r[a] for a in sub)
        for s in np.unique(sums[valid]):
            rows=ao[valid & (sums==s)]
            yield rr, int(s), rows[:,None]+ai

@lru_cache(None)
def small_groups(r):
    return tuple(proper_groups(r))

# B_h(t)=(1+x+...+x^h)/(1+x)^h for t=x/(1+x)^2.
B=[(1,),(1,)]
for h in range(2,13):
    p=list(B[-1])+[0]
    for q,v in enumerate(B[-2]): p[q+1]-=v
    while p[-1]==0:p.pop()
    B.append(tuple(p))

def mul(a,b,scale):
    y=a*(scale*b[0])
    for q in range(1,len(b)):
        y[:,q:]+=a[:,:-q]*(scale*b[q])
    return y

@lru_cache(None)
def aug(r,c):
    # Bottom row of Q^{-1}, for the restriction to these full blocks plus
    # c coloops, in the unshifted product basis prod binom(m_i,b_i).
    n=len(r).bit_length()-1
    a=np.zeros((3**n,6),dtype=object)
    R=r[-1]+c
    if not R:
        a[0,0]=1
        return a
    for d in range(c):
        h=c-d
        a+=mul(aug(r,d),B[h],(-1)**(h+1)*comb(c,d))
    for rr,s,addr in small_groups(r):
        loc=0
        for d in range(c+1):
            h=R-rr[-1]-s-d
            assert h>0
            loc=loc+mul(aug(rr,s+d),B[h],(-1)**(h+1)*comb(c,d))
        a[addr]+=loc
    return a

D=np.array([[int(k==0),-(-1)**k*68**(5-k),(-1)**k*12**(5-k),
             -(-1)**k*3**(5-k),(-1)**k,int(k==5)] for k in range(6)],dtype=object)

def expansion(r):
    n=len(r).bit_length()-1
    R=r[-1]
    a=np.zeros((3**n,6),dtype=object)
    # H*=Q^{-1}Z. Eliminating the top diagonal term replaces Q_h
    # by Q_h-Z_h with the opposite sign, hence the factor B_{h-1}.
    for rr,s,addr in proper_groups(r):
        h=R-rr[-1]-s
        a[addr]+=mul(aug(rr,s),B[h-1],(-1)**(h+1))
    a=a.reshape((3,)*n+(6,))
    for i in range(n):
        v=np.moveaxis(a,i,0)
        v[0]+=3*(v[1]+v[2])
        v[1]+=3*v[2]
    return a.reshape(-1,6)

def describe(i,j):
    import time
    vk,vp,fk,fp,_,_=orbits()
    start=time.monotonic()
    p=expansion(rho(i,j))
    d=p@D
    nz=np.any(p!=0,axis=1)
    print("orbit",i,j,"pi",vp[i],"sigma",fp[j],flush=True)
    print("base gamma",p[0].tolist(),"base D",d[0].tolist(),flush=True)
    print("nonzero",sum(nz),"D minima on nonzero",d[nz].min(axis=0).tolist(),
          "negative rows",np.count_nonzero(np.any(d<0,axis=1)), "seconds",round(time.monotonic()-start,2),flush=True)
    return p
'''
(work/"wvaf.py").write_text(src)
sys.path.insert(0,str(work))
import wvaf as z
from collections import Counter
vk,vp,fk,fp,reps,ng=z.orbits()
print("wheel automorphisms, distinct V and F labelings, joint orbits:",
      ng,len(vk),len(fk),len(reps),"orbit sizes:",sorted(Counter(o for i,j,o in reps).items()),flush=True)
w4={a for a in z.quart if z.W[a]<4}
def overlap(ij):
    i,j,o=ij
    v,f=set(vk[i]),set(fk[j])
    return (len(w4&v&f),len(w4&v)+len(w4&f)+len(v&f))
ij=max(reps,key=overlap)
print("maximum lexicographic (triple overlaps, total pair overlaps):",overlap(ij),flush=True)
p=z.describe(*ij[:2])
```
