```python
from itertools import product
from math import comb, prod
from fractions import Fraction
import numpy as np

def screen(parts):
    V = list(product(*(range(n+1) for n in parts)))
    sh = [s for s in V if sum(s) <= 4]
    four = [s for s in sh if sum(s) == 4]
    def le(u,v): return all(x<=y for x,y in zip(u,v))
    def mask(pred): return sum(1<<i for i,v in enumerate(V) if pred(v))
    inc = [mask(lambda v: not le(v,u) and not le(u,v)) for u in V]
    def antichains(P,A):
        yield A
        while P:
            bit=P&-P
            P-=bit
            yield from antichains(P & inc[bit.bit_length()-1], A|bit)
    A=np.fromiter(antichains((1<<len(V))-1,0), dtype=np.uint64)
    def weight(s): return prod(comb(n,k) for n,k in zip(parts,s))
    size=np.zeros(len(A),dtype=np.int32)
    def hit(m): return (A & np.uint64(m)) != 0
    for i,v in enumerate(V): size+=weight(v)*hit(1<<i)
    h=np.zeros((5,len(A)),dtype=np.int32)
    b=np.zeros_like(size)
    t=np.zeros_like(size)
    absent={y:~hit(mask(lambda v:le(y,v))) for y in four}
    for s in sh:
        ok=np.ones(len(A),dtype=bool)
        for z in product(*(range(k+1) for k in s)):
            ok &= hit(mask(lambda v: all(i<=j<=i+n-k for i,j,n,k in zip(z,v,parts,s))))
        h[sum(s)]+=weight(s)*ok
        if sum(s)!=4: continue
        c=tuple(n-k for n,k in zip(parts,s))
        b+=weight(s)*(ok & ~hit(mask(lambda v:le(v,s) or le(c,v))))
        t+=weight(s)*(ok & np.logical_or.reduce([absent[y] for y in four if le(y,c)]))
    D=np.array([252,224,189,144,84])@h-252*size
    assert D.min()==0
    def best(q):
        idx=np.flatnonzero(q)
        if not len(idx): return None
        # Find the exact minimum by cross multiplication and certify it over the whole batch.
        i=idx[np.argmin(D[idx]/q[idx])]
        assert np.all(D[idx]*int(q[i])>=q[idx]*int(D[i]))
        return (Fraction(int(D[i]),int(q[i])), [v for j,v in enumerate(V) if int(A[i])>>j&1],
                (int(size[i]),h[:,i].tolist(),int(D[i]),int(b[i]),int(t[i])))
    return len(A),best(b),best(t)

lo,hi=Fraction(0),Fraction(42)
for a in range(1,4):
    for b in range(a,(9-a)//2+1):
        p=(a,b,9-a-b)
        N,B,T=screen(p)
        if B: hi=min(hi,B[0])
        if T: lo=max(lo,42-T[0])
        print(p,N,"min D/b",B,"min D/t",T,"interval",str(lo),str(hi),flush=True)
```
