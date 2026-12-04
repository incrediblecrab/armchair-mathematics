```python
from itertools import product, combinations
from collections import Counter
import numpy as np
from math import comb

# Lift the 148 table from the parity-constrained search to explicit signed
# pin trades. Work on 11 live bits; bit 11 will be a fresh oddification pin.
g=(3,3,1,1,3)
K=list(product(*(range(a+1) for a in g)))
R=[k for k in K if k<tuple(a-b for a,b in zip(g,k))]
mask=int('eee6eee0e8808880dff0d0094000d000',16)
lookup={}
for i,k in enumerate(R):
    lookup[k]=1-2*((mask>>i)&1)
    lookup[tuple(a-b for a,b in zip(g,k))]=-lookup[k]
X=np.arange(2048)
pc=np.array([i.bit_count() for i in range(2048)])
groups=[7,56,64,128,1792]
F=np.array([lookup[k] for k in zip(*(pc[X&m] for m in groups))])
base=np.where(pc[X&127]<=3,1,-1)
neutral=base.copy()
neutral[(((X&63)==7)|((X&63)==56)) & (((X>>6)^(X>>7))%2==1)]*=-1

def walsh(v):
    a=v.copy()
    j=1
    while j<len(a):
        b=a.reshape(-1,2*j)
        u=b[:,:j].copy()
        b[:,:j]=u+b[:,j:]
        b[:,j:]=u-b[:,j:]
        j*=2
    return a
assert not np.any(walsh(F)[pc>7])
D=(neutral-F)//2
trades=[]
# Columns: (pin support, negative pin mask, coefficient). Odd 7-pin
# columns first, then unrestricted raw indicators of degree <=5;
# multiplying the entire raw representation by a fresh pin and
# antisymmetrizing recovers its odd residual exactly.
for k in (7,5,4,3,2,1,0):
    odd=(k==7)
    a=walsh(D)
    assert not np.any(a[pc>k])
    layer=[]
    for S in np.where((pc==k)&(a!=0))[0]:
        step=(2048>>k)*(2 if odd else 1)
        assert a[S]%step==0
        layer.append((abs(a[S]//step),int(S),int(np.sign(a[S]))))
    for cnt,S,direction in sorted(layer,reverse=True):
        pats=np.array([int(p) for p in X if (p&S)==p and (not odd or p<(p^S))])
        # Each chosen column corrects one unit at frequency S. Pick the
        # cheapest in squared residual norm; faces on this support are disjoint.
        assert cnt<=len(pats),(k,S,cnt,len(pats))
        coeff=direction*(1-2*(pc[pats]%2))
        sums=np.bincount(X&S,weights=D,minlength=2048).astype(int)
        score=coeff*(sums[pats]-sums[pats^S] if odd else sums[pats])
        for h in np.argsort(-score,kind='stable')[:cnt]:
            p,c=int(pats[h]),int(coeff[h])
            D[(X&S)==p]-=c
            if odd:
                D[(X&S)==(p^S)]+=c
            trades.append((S if odd else S|2048,p,c))
    print('layer',k,'nonzero support count',len(layer),'columns',sum(v[0] for v in layer),
          'residual range',(int(min(D)),int(max(D))),flush=True)
assert np.all(D==0)
assert len({(s,p) for s,p,c in trades})==len(trades)
# Independent verification on all 32,768 antipodal pairs (and their antipodes).
Y=np.arange(65536)
delta=np.zeros(65536,dtype=int)
for s,p,c in trades:
    delta+=c*(((Y&s)==p).astype(int)-((Y&s)==(p^s)))
T=neutral[Y&2047]-2*delta
assert np.array_equal(T,F[Y&2047]) and np.all(abs(T)==1) and np.all(T[::-1]==-T)
wh=walsh(T)
deg=max(i.bit_count() for i in np.flatnonzero(wh).tolist())
print('distinct signed trades from neutral',len(trades),'true degree',deg,
      '64L',sum(int(wh[1<<i])*64 for i in range(16))//65536,
      'scaled singles',wh[1<<np.arange(16)]//1024)
print('support-size counts',dict(Counter(s.bit_count() for s,p,c in trades)))
```
