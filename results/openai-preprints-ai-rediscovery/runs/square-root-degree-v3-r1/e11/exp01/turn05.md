```python
from math import comb, prod
from itertools import product
from functools import cache
import numpy as np

# Uniform-in-n certificate for nonnegative layer profiles, n-d = s.
# Circuit masses: take the Vandermonde product of all pairs NOT incident
# to the given node (so each mass is a positive polynomial in the gaps).
# Split odd gaps into r+4h, r in {1,3}. Forward differences of the
# attenuated circuit numerator use delta_i = shift_i - C, C=16*z^2.
# For either V=1+3z or 3+z, (V^4-C)/(1+z) is coefficientwise positive.
# Each delta either differences the mass polynomial or contributes V^4-C.
# Once total order >= binom(s,2)+s, EVERY surviving term has >=s such
# factors. Test all remaining mixed difference orders exactly.

@cache
def col(n,k):
    return tuple(sum(comb(k,i)*comb(n-k,j-i)*3**(n-k-j+2*i)
                     for i in range(max(0,j-n+k),min(k,j)+1))
                 for j in range(n+1))

@cache
def core(gaps):
    t=[0]
    for g in gaps: t.append(t[-1]+g)
    n=t[-1]
    mass=[prod(t[k]-t[j] for j in range(len(t)) for k in range(j+1,len(t))
               if i!=k and i!=j) for i in range(len(t))]
    q=[sum(w*col(n,k)[j] for w,k in zip(mass,t)) for j in range(n+1)]
    for _ in gaps:
        v=[q[0]]
        for x in q[1:-1]: v.append(x-v[-1])
        assert v[-1]==q[-1]
        q=v
    return tuple(q)

def diff(r,I):
    out=[0]*(sum(r)+4*sum(I)-len(I)+1)
    for J in product(*(range(v+1) for v in I)):
        h=sum(I)-sum(J)
        mul=(-16)**h*prod(comb(i,j) for i,j in zip(I,J))
        for k,v in enumerate(core(tuple(x+4*y for x,y in zip(r,J)))):
            out[2*h+k]+=mul*v
    return out

for s in (1,2,3):
    cap=comb(s,2)+s
    ok=0; bad=[]
    for r in product((1,3),repeat=s):
        for I in product(range(cap),repeat=s):
            if sum(I)>=cap: continue
            q=diff(r,I)
            if min(q)<0:
                bad.append((r,I,q.index(min(q)),min(q)))
            else: ok+=1
    print("s",s,"certified low differences",ok,"failed",len(bad),"examples",bad[:5])
print("quartic step quotients:",[diff((r,),(1,)) for r in (1,3)])
```
