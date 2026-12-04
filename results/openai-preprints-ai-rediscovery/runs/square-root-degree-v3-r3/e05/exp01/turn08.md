```python
from math import comb, sqrt
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.sparse import block_diag, csr_matrix
from scipy.optimize import linprog

# Quartic selector outer bound with Boolean Fourier-energy costs.
# W_ab is the sum of 8*fhat(S) over the (a,b) orbit, and E_ab the
# sum of squares of those integer entries. Unlike a shell LP this also
# charges all genuinely relevant variables, so use actual (unpadded) arity.
def ch(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@lru_cache(None)
def char(n,i,a):
    return sum((-1)**j*ch(i,j)*ch(n-i,a-j) for j in range(a+1))/ch(n,a)

def model(m,k):
    n=m+k
    ab=[(a,b) for a in range(min(m,4)+1) for b in range(min(k,4-a)+1)]
    A,B=np.array(ab).T
    t=A+B
    mult=np.array([ch(m,a)*ch(k,b) for a,b in ab])
    l=len(ab)
    rows=[]
    def add(w,e,rhs):
        # homogenize using the mixing weight in the final column
        rows.append(np.r_[w,e,-rhs])
    zero=np.zeros(l)
    for i,j in product(range(m+1),range(k+1)):
        v=np.array([char(m,i,a)*char(k,j,b) for a,b in ab])
        add(v,zero,8)
        add(-v,zero,8)
    # Convex minorant h(x)>= (2j+1)*|x|-j(j+1) of x^2 at integer x.
    for i in range(l):
        w=zero.copy(); w[i]=1
        for j in range(min(7,int(8/sqrt(mult[i])))+1):
            add((2*j+1)*w,-w,j*(j+1)*mult[i])
            add(-(2*j+1)*w,-w,j*(j+1)*mult[i])
    add(zero,np.ones(l),64)
    add(zero,-np.ones(l),-64)
    # The discrete derivative of an actual variable is nonzero on at
    # least 1/8 of uniform inputs and takes only values in {-1,0,1}.
    for u,e,num in [((1,0),A,m),((0,1),B,k)]:
        if not num:continue
        add(zero,-e,-8*num)
        w=zero.copy();w[ab.index(u)]=8
        add(w,-e,0);add(-w,-e,0)
    # On a uniformly random face, the expected Fourier coefficient
    # energy at a given degree is a weighted sum of global energies
    # (random fixed signs kill all cross terms). In particular the
    # expected *total* singleton energy controls both signed singleton
    # sums by integer granularity on every such face.
    # Restrict to u positive-direction and v negative-direction live
    # bits. Average over which are live, and over unbiased fixed signs.
    for u,v in product(range(min(m,5)+1),range(min(k,5)+1)):
        if not 1<=u+v<=5:continue
        for pos in [True,False]:
            live=u if pos else v
            if not live:continue
            bank=m if pos else k
            idx=(1,0) if pos else (0,1)
            w=zero.copy()
            gran=2**(4-min(4,u+v))
            w[ab.index(idx)]=gran*live/bank
            en=np.array([ch(a,int(pos))*ch(m-a,u-int(pos))/ch(m,u)*
                         ch(b,int(not pos))*ch(k-b,v-int(not pos))/ch(k,v)
                         for a,b in ab])
            add(w,-en,0);add(-w,-en,0)
    return csr_matrix(np.array(rows)),A,B

def envelope(n,ps):
    models=[model(m,n-m) for m in range(n+1)]
    mat=block_diag([v[0] for v in models],format="csr")
    L=np.concatenate([np.r_[np.zeros(2*len(a)),1] for _,a,b in models])
    out=[]
    for p in ps:
        z=1-2*p
        # q=(1 - weighted sign response)/2, signed M=partial+ - partial-.
        Q=np.concatenate([np.r_[-z**(a+b)/16,np.zeros(len(a)),0.5]
                          for _,a,b in models])
        Y=np.concatenate([np.r_[(a-b)*z**np.maximum(a+b-1,0)/8,np.zeros(len(a)+1)]
                          for _,a,b in models])
        # Include constants, allowing some gates to have fewer live variables.
        # This LP tests gates of arity exactly n together with constants only.
        from scipy.sparse import hstack
        mat2=hstack([mat,csr_matrix((mat.shape[0],2))],format='csr')
        c=np.r_[-Y,0,0]
        bounds=[(None,None)]*len(Y)+[(0,None)]*2
        res=linprog(c,A_ub=mat2,b_ub=np.zeros(mat2.shape[0]),
                    A_eq=np.vstack([np.r_[L,1,1],np.r_[Q,0,1]]),
                    b_eq=[1,p],bounds=bounds,method="highs")
        if not res.success:raise RuntimeError(res.message)
        at=0; mix=[]
        for m,(_,a,b) in enumerate(models):
            at+=2*len(a)+1
            if res.x[at-1]>1e-6:mix.append((m,round(res.x[at-1],4)))
        out.append((p,round(-res.fun,6),mix,round(-res.eqlin.marginals[1],5)))
    return out
for n in [8,10,12,16,20,24,28,30,31,32]:
    rr=envelope(n,[1/8,1/4,5/16,3/8,13/32,7/16,1/2])
    print("actual n",n,"(p, envelope):",[(p,g) for p,g,_,_ in rr],
          "peak mix and dual slope",max(rr,key=lambda v:v[1])[2:],flush=True)
```
