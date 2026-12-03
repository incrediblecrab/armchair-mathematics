```python
# Move the Chebyshev argument off the endpoints: v(x)=x/sqrt(n),
# u = lambda*(1,...,1)/sqrt(n) + sqrt(1-lambda^2)*e_extra.
# Mix its degree-d kernel with a parity law of random odd length <= d.
# Probe how much mixing is allowed by triangle/pentagon/chain cuts.
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import numpy as np
from itertools import product,combinations
rng=np.random.default_rng(81462)

def experiment(m,ds):
    X=np.array([(1,)+s for s in product((1,-1),repeat=m-1)],float)
    pr=list(combinations(range(m),2))
    i,j=np.array(pr).T
    pair=X[:,i]*X[:,j]
    cuts=X[:,i]*X[:,j]
    best=np.ones((len(ds),2))
    at={}
    for batch in range(75):
        n=2000
        if batch%3==0:
            # Hamming chains, including intervals much smaller than 1/d.
            lengths=10**rng.uniform(-7,0,(n,m))
            lengths/=lengths.sum(axis=1,keepdims=True)
            L=np.zeros((n,len(X)))
            chain=[np.where(np.all(X==np.array((1,)*k+(-1,)*(m-k)),axis=1))[0][0]
                   for k in range(1,m+1)]
            L[:,chain]=lengths
        elif batch%3==1:
            L=10**rng.uniform(-8,0,(n,len(X)))
            L/=L.sum(axis=1,keepdims=True)
        else:
            L=rng.dirichlet(np.full(len(X),0.3),size=n)
        # Fraction of columns in each relative pattern, and orientation bias
        # conditional on the pattern, specify genuine limiting cube points.
        bias=rng.uniform(-1,1,(n,len(X)))
        if batch%4==0: bias=np.sign(bias)
        a=(L*bias)@X
        t=np.clip(L@pair,-1,1)
        for z,d in enumerate(ds):
            for k,lam in enumerate((0.5,1.)):
                s=lam*a
                theta=np.arccos(np.clip(s,-1,1))
                T=np.cos(d*theta)
                U=np.divide(np.sin(d*theta),np.sin(theta),out=np.full_like(s,d),
                            where=np.abs(np.sin(theta))>1e-10)
                h=T[:,i]*T[:,j]+U[:,i]*U[:,j]*(t-s[:,i]*s[:,j])
                h0=t*((1+t*t)/2)**((d-1)//2)
                # Compare b'Hb-1 for all b in {+-1}^m at once.
                lo=(m-1)/2+h0@cuts.T
                hi=(m-1)/2+h@cuts.T
                w=np.ones_like(lo)
                np.divide(np.maximum(0,lo),lo-hi,out=w,where=(hi < -1e-9))
                r,c=np.unravel_index(w.argmin(),w.shape)
                if w[r,c]<best[z,k]:
                    best[z,k]=w[r,c]
                    at[z,k]=(batch%3,a[r].round(5),t[r].round(5),X[c].astype(int))
    print("config size",m,"lambda=1/2 vs lambda=1; sampled maximum allowed lift weight")
    for d,ws in zip(ds,best):
        # The limiting singleton objective of the lift is 1+lambda^2*(d^2-1).
        print(d,ws.round(8),"trimmed lift contribution/d at sampled cutoff",
              round(ws[0]*(1+(d*d-1)/4)/d,5),flush=True)
    print("most restrictive trimmed configuration at largest d",at.get((len(ds)-1,0)),flush=True)
for m in (3,5):
    experiment(m,[3,7,15,31,63,127])
```
