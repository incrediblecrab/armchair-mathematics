```python
from itertools import product
from math import comb, prod
from fractions import Fraction
import numpy as np

def test(N):
    V = list(product(*(range(n+1) for n in N)))
    ix = {a:i for i,a in enumerate(V)}
    def le(a,b): return all(x<=y for x,y in zip(a,b))
    wt = [prod(comb(n,x) for n,x in zip(N,a)) for a in V]
    inc = [sum(1<<j for j,b in enumerate(V) if not le(a,b) and not le(b,a)) for a in V]
    shapes = []
    for s in V:
        if sum(s)>4: continue
        masks = []
        for t in product(*(range(x+1) for x in s)):
            masks.append(np.uint64(sum(1<<j for j,a in enumerate(V)
                                       if all(u<=v<=u+n-z for u,v,n,z in zip(t,a,N,s)))))
        owners = np.uint64((1<<ix[s])|(1<<ix[tuple(n-x for n,x in zip(N,s))]))
        shapes.append((sum(s),wt[ix[s]],masks,owners))
    cnt = pos = ties = 0
    peak = best_ratio = witness = None
    batch = []
    weights = np.array([252,224,189,144,84],dtype=np.int32)
    def flush():
        nonlocal cnt,pos,ties,peak,best_ratio,witness
        if not batch: return
        f = np.array([v[0] for v in batch],np.uint64)
        size = np.array([v[1] for v in batch],np.int32)
        h = np.zeros((5,len(f)),np.int32)
        b = np.zeros(len(f),np.int32)
        for r,w,patterns,owners in shapes:
            sh = np.ones(len(f),bool)
            for cell in patterns: sh &= (f&cell)!=0
            h[r] += w*sh
            if r==4: b += w*(sh & ((f&owners)==0))
        slack = weights@h-252*size
        score = 42*b-slack
        cnt += len(f)
        pos += int((b>0).sum())
        ties += int(((score==0)&(b>0)).sum())
        eligible = np.flatnonzero(b>0)
        if len(eligible):
            val=int(score[eligible].max())
            peak=val if peak is None else max(peak,val)
            # Floating ratio selects only a candidate, integer products certify the minimum.
            i=eligible[np.argmin(slack[eligible]/b[eligible])]
            assert np.all(slack[eligible].astype(np.int64)*int(b[i]) >=
                          b[eligible].astype(np.int64)*int(slack[i]))
            ratio=Fraction(int(slack[i]),int(b[i]))
            if best_ratio is None or ratio<best_ratio:
                best_ratio=ratio
                witness=([a for j,a in enumerate(V) if int(f[i])>>j&1],
                         int(size[i]),h[:,i].tolist(),int(b[i]),int(score[i]))
        batch.clear()
    def enum(rem,f,size):
        batch.append((f,size))
        if len(batch)==8192: flush()
        while rem:
            bit=rem&-rem; rem-=bit; j=bit.bit_length()-1
            enum(rem&inc[j],f|bit,size+wt[j])
    enum((1<<len(V))-1,0,0); flush()
    a,c,d=(v+1 for v in N)
    mac=prod(Fraction(i+j+k-1,i+j+k-2)
             for i in range(1,a+1) for j in range(1,c+1) for k in range(1,d+1))
    assert cnt==mac
    if witness:
        spec,size,hh,b,score=witness
        blocks=[]; offset=0
        for n in N: blocks.append(((1<<n)-1)<<offset); offset+=n
        H=[v for v in range(512) if tuple((v&m).bit_count() for m in blocks) in spec]
        assert len(H)==size and not any(a!=z and a&z==a for a in H for z in H)
        sh=[x for x in range(512) if len({a&x for a in H})==1<<x.bit_count()]
        assert hh==[sum(x.bit_count()==k for x in sh) for k in range(5)]
        assert b==sum(x.bit_count()==4 and all((a&x)!=a and (a&(511^x))!=(511^x)
                                             for a in H) for x in sh)
    print(N,"families",cnt,"b>0",pos,"peak at b>0",peak,"ties",ties,
          "min slack/b",best_ratio,"witness",witness,flush=True)

for a in range(3,8):
    for c in range(1,a+1):
        d=9-a-c
        if 1<=d<=c: test((a,c,d))
```
