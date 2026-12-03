```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# The two remaining dependent cores are projections by relation directions
# 1 and 134. In their 4-dimensional double span, every transverse-balanced
# nine-subset must have its signed sum in a set of just 10 or 2 holes.
# Enumerate ALL zero-total transverse histograms in F3^3 up to AGL, then
# test every quota against the holes, without using the rank-five results.
p5=3**np.arange(5)
v=np.arange(243)[:,None]//p5%3
V=np.column_stack((v,-v.sum(axis=1)%3))
U=(V==1).sum(axis=1)==(V==2).sum(axis=1)
p4=3**np.arange(4)
Q=np.arange(81)[:,None]//p4%3
A=((Q[:,None]+Q[None,:])%3)@p4
S=((Q[:,None]-Q[None,:])%3)@p4
holes=[]
for d in (1,134):
    i=np.flatnonzero(v[d])[0]
    pi=np.delete((v-v[:,i,None]*int(v[d,i])*v[d])%3,i,axis=1)@p4
    h=tuple(sorted(set(range(81))-set(map(int,pi[U]))))
    holes.append(h)
print("dependent-core hole sets:",holes,flush=True)
assert list(map(len,holes))==[10,2]

@lru_cache(None)
def fit(h,ns):
    if not ns: return bool(h)
    n=ns[0]
    if n>len(h): return False
    if len(ns)==1: return True
    hs=set(h)
    for a in combinations(h,n):
        dif=S[list(a),a[0]]
        er=tuple(x for x in h if all(int(z) in hs for z in A[x,dif]))
        if fit(er,ns[1:]): return True
    return False

@lru_cache(None)
def quotas(shape):
    # For a quota s<=m/2, divide m distinct points into s disjoint
    # nonempty groups, select one from each, and keep the remaining
    # quotas fixed. Reflection handles selection of m-s points.
    # A translated Minkowski sum of the indicated sizes must fit in H.
    rows=[[],[]]
    def rec(i,left,j,sizes):
        if i==len(shape):
            if left or tuple(j)>tuple(m-x for m,x in zip(shape,j)): return
            ns=tuple(sorted(sizes,reverse=True))
            for z,h in enumerate(holes):
                if not fit(h,ns): rows[z].append(j)
            return
        m=shape[i]
        for x in range(max(0,left-sum(shape[i+1:])),min(m,left)+1):
            s=min(m-x,x)
            if s:
                k,r=divmod(m,s)
                f=(k,)*(s-r)+(k+1,)*r
            else: f=()
            rec(i+1,left-x,j+(x,),sizes+f)
    rec(0,9,(),())
    return tuple(np.array(j,dtype=np.int8).reshape(-1,len(shape)) for j in rows)

@lru_cache(None)
def compositions(k):
    return np.diff(np.array([(0,)+s+(18,) for s in combinations(range(1,18),k-1)],
                            dtype=np.int16),axis=1)

@lru_cache(None)
def coeff(q,k):
    from math import comb
    # [x^k](1-x)^(-q)
    return comb(q+k-1,k)

out=Counter(); weighted=Counter(); open_examples=[[],[]]; open_shapes=[Counter(),Counter()]
support_counts=Counter()
for r,flats in [(0,27),(1,117),(2,39),(3,1)]:
    n=3**r
    p=3**np.arange(r,dtype=np.int16)
    y=np.arange(n,dtype=np.int16)[:,None]//p%3
    frame=[0]+list(map(int,p))
    order=np.array(frame+[i for i in range(n) if i not in frame])
    f=len(frame); lab=np.argsort(order)
    if r:
        mats=y[np.array(list(product(range(1,n),repeat=r)))]
        lin=((y[None,:,:]@mats)%3)@p
        lin=lin[np.all(np.sort(lin,axis=1)==np.arange(n),axis=1)]
        add=((y[:,None]+y[None,:])%3)@p
        aff=np.concatenate([lab[add[t,lin[:,order]]].astype(np.uint8) for t in range(n)])
    else: aff=np.array([[0]],dtype=np.uint8)
    bits=1<<np.arange(n,dtype=np.uint32)
    pre=np.bitwise_or.reduce(bits[np.argsort(aff,axis=1)[:,:f]],axis=1)
    seen=np.zeros(1<<(n-f),dtype=bool)
    for tail in range(len(seen)):
        if seen[tail] or f+tail.bit_count()>18: continue
        mask=(tail<<f)+(1<<f)-1
        k=mask.bit_count()
        ix=np.array([i for i in range(n) if mask>>i&1])
        can=np.flatnonzero((pre&mask)==pre)
        im=aff[can][:,ix]
        scores=np.bitwise_or.reduce(bits[im],axis=1)
        seen[scores>>f]=True
        stab=im[scores==mask]
        support_counts[r,k]+=1
        ij=np.searchsorted(ix,stab)
        induced=np.unique(ij,axis=0)
        coords=y[order[ix]]
        full=compositions(k)
        full=full[np.all(full@coords%3==0,axis=1)]
        if not len(full): continue
        # Lexicographically smallest multiplicity vector under the support
        # stabilizer. Two 45-bit words avoid any integer overflow.
        cut=min(k,9)
        def pack(x):
            return x @ (32**np.arange(x.shape[1]-1,-1,-1,dtype=np.int64))
        a=pack(full[:,:cut]); b=pack(full[:,cut:])
        keep=np.ones(len(full),dtype=bool)
        eq=np.zeros(len(full),dtype=np.int32)
        for g in induced:
            aa=pack(full[:,g[:cut]]); bb=pack(full[:,g[cut:]])
            keep &= (aa>a)|((aa==a)&(bb>=b))
            eq+=(aa==a)&(bb==b)
        base=flats*len(aff)//len(stab)
        for h,e in zip(full[keep],eq[keep]):
            w=base*(len(induced)//int(e))
            perm=np.argsort(-h,kind="stable")
            shape=tuple(map(int,h[perm]))
            c=coords[perm].astype(np.int8)
            # Convert three ternary coordinates to two or three dot
            # products only; all intermediate sums have magnitude <=18.
            for z,j in enumerate(quotas(shape)):
                dead=bool(len(j) and np.all(j@c%3==0,axis=1).any())
                out[z,dead]+=1; weighted[z,dead]+=w
                if not dead:
                    open_shapes[z][shape]+=1
                    if len(open_examples[z])<8:
                        open_examples[z].append((tuple(map(int,order[ix])),tuple(map(int,h))))
    print("finished transverse affine rank",r,"cumulative orbit counts",sorted(out.items()),flush=True)
expected=(coeff(27,18)+26*coeff(9,6))//27
for z,d in enumerate((1,134)):
    assert weighted[z,True]+weighted[z,False]==expected
    print("core",d,"transverse profiles (orbits / labeled):",
          [(s,out[z,s],weighted[z,s]) for s in (True,False)],flush=True)
    print("open multiplicity shapes:",sorted(open_shapes[z].items()))
    print("first open profiles (point codes, positive counts):",open_examples[z])
```
