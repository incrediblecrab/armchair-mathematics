```python
from itertools import product
from collections import Counter
from math import comb, prod
from time import monotonic
import numpy as np

# Exhaust ALL wing fibers, not sampled rows, for the two mask-zero clusters.
# A_i=3i, x_i=p(A_i,A_{i+1}), z=p06, w_i=p(A_i,3i+2).
# Ptolemy projects u_i=3i+1 onto L=A_i or R=A_{i+1}, with weights
# (1+x_i)/w_i or 1, both divided by x_i. Each of the four peripheral
# factors is (1+x_i)/w_i. K_i = number of L projections at wing i.
#
# For fixed K all projected core configurations have the same four vertex
# degrees. After expanding p39=(x0*x2+x1*x3)/z, the z exponent is fixed
# and the four x exponents vary by h*(1,-1,1,-1). Thus their coefficients
# H_K(h) are read exactly by setting (x0,x1,x2,x3,z)=(t,1,1,1,1).
# Keep track of L choices by four formal variables S_i throughout.
zero=(0,)*5
def term(left,h):
    return tuple(int(i in left) for i in range(4))+(h,)
def side(i):
    j=(i+1)%4
    # LL gives x_i, LR the core diagonal, RR x_j; RL is zero.
    return ([term((i,j),int(i==0)),term((i,),0),term((),int(j==0))]
            + ([term((i,),1)] if i%2 else []))
central=(
    [term((0,2),0),term((0,),0),term((2,),0),term((),0),term((),1)],
    [term((1,3),0),term((1,3),1),term((1,),1),term((3,),0),term((),0)]
)
def times(A,F):
    shape=tuple(n+s for n,s in zip(A.shape,map(max,zip(*F))))
    B=np.zeros(shape,dtype=np.int64)
    for e in F:
        B[tuple(slice(v,v+n) for v,n in zip(e,A.shape))]+=A
    return B

# A coefficient row in any of the four directions is a shift/reversal of
# a convolution: multiply H_K(h) pointwise by three binomial sequences
# binom(K_i+1, fixed_i - sign_i*h), then convolve with the fourth.
# Consequently interval support and LC of H_K certify EVERY Laurent row
# at this K (the other five directions have singleton slices by grading).
def check(H):
    R=H.reshape(-1,H.shape[-1])
    pos=R!=0
    lengths=pos.sum(axis=1)
    starts=pos[:,0].astype(int)+np.count_nonzero(pos[:,1:] & ~pos[:,:-1],axis=1)
    bad=starts>1
    x,y,z=R[:,:-2],R[:,1:-1],R[:,2:]
    if R.max()<=3037000499:
        bad|=np.any(y*y<x*z,axis=1)
    else:
        # Products may exceed int64, but coefficients themselves cannot:
        # their total is at most 3^2 * 4^16 * 5^8 < 2^63.
        small=(x<=3037000499)&(y<=3037000499)&(z<=3037000499)
        ij=np.nonzero(~small)
        tests=(y*y<x*z)&small
        tests[ij]=y[ij].astype(object)**2<x[ij].astype(object)*z[ij].astype(object)
        bad|=np.any(tests,axis=1)
    return (int(np.count_nonzero(lengths)),int(np.count_nonzero(lengths>=2)),
            int(np.maximum(lengths-2,0).sum()),int(lengths.max()),np.flatnonzero(bad))

start=monotonic()
stats=Counter(); failed=[]; longest=None; verified_example=None
unit=np.ones((1,)*5,dtype=np.int64)
low=times(times(unit,side(0)),side(2))
assert 3**2*4**16*5**8 < 2**63
grid=(1,2,4,8)
# Check priority cases first. Reuse intermediate products within each batch.
for priority in (True,False):
    for d,a,b in product(range(2),range(1,9),range(1,9)):
        cs=[c for c in range(1,9) if ((a in grid and b in grid and c in grid)==priority)]
        if not cs: continue
        if monotonic()-start>235: break
        H=low
        for i,n in ((1,a),(3,b)):
            for _ in range(n): H=times(H,side(i))
        for c in range(1,max(cs)+1):
            H=times(H,central[d])
            if c not in cs: continue
            assert int(H.sum())==9*4**(a+b)*5**c
            fibers,mixed,triples,ml,bad=check(H)
            stats["monomials"]+=1
            stats["priority monomials"]+=priority
            stats["nonempty K fibers"]+=fibers
            stats["fibers with multiple core heights"]+=mixed
            stats["interior core positions"]+=triples
            stats["uncertified K fibers"]+=len(bad)
            if len(bad) and len(failed)<4:
                K=tuple(map(int,np.unravel_index(bad[0],H.shape[:4])))
                failed.append((d,(a,b,c),K,tuple(map(int,H[K]))))
            if longest is None or ml>longest[0]:
                idx=int((H!=0).sum(axis=-1).argmax())
                K=tuple(map(int,np.unravel_index(idx,H.shape[:4])))
                row=H[K]; ix=np.flatnonzero(row)
                longest=(ml,d,(a,b,c),K,int(ix[0]),tuple(map(int,row[ix[0]:ix[-1]+1])))
            # Independently reproduce a full Laurent row from the first direct
            # Ptolemy screen. This also fixes the sign and origin of h.
            if (d,a,b,c)==(0,1,2,4):
                K=(7,2,4,2); deg=(1+b+c,a+1,1+a+c,b+1)
                s=[K[i]+deg[i-1]-K[i-1] for i in range(4)]
                z=(s[0]+s[2]-s[1]-s[3])//2
                off=tuple(x-y for x,y in zip((0,s[1],s[2]-z-s[1],s[3]-s[2]+z+s[1]),deg))
                A={}
                for h,v in enumerate(map(int,H[K])):
                    if not v: continue
                    o=tuple(off[i]+(-1)**i*h for i in range(4))
                    for i,fixed in ((1,-1),(2,-3),(3,2)):
                        t=fixed-o[i]
                        v*=comb(K[i]+1,t) if 0<=t<=K[i]+1 else 0
                    if v:
                        for t in range(K[0]+2):
                            q=o[0]+t
                            A[q]=A.get(q,0)+v*comb(K[0]+1,t)
                verified_example=(min(A),tuple(A[q] for q in range(min(A),max(A)+1)))
                assert verified_example==(-6,(450,4050,16200,37800,56700,56700,37800,16200,4050,450))
    if monotonic()-start>235: break
print("mask-zero exhaustive core check:",dict(stats))
print("longest conditional core row (len,d,routes,K,h0,H):",longest)
print("independent Laurent-row crosscheck:",verified_example)
print("failed sufficient tests (NOT counterexamples):",failed)
```
