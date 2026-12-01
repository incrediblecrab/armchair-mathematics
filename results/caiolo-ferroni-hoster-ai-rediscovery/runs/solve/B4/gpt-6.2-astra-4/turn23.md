```python
from itertools import permutations
import numpy as np
from sympy import Poly, symbols, Rational, oo
def family(s):
    d=s//2
    P=np.zeros((s,d+2),dtype=int)
    Q=P.copy()
    for w in permutations(range(s)):
        des={i for i in range(s-1) if w[i]>w[i+1]}
        if any(i+1 in des for i in des):continue
        P[w[0],len(des)]+=1
        if 0 not in des:Q[w[0],1+len(des)]+=1
    return [p[:np.nonzero(p)[0][-1]+1].tolist() for p in [*P,*Q] if any(p)]
for s in range(3,10):
    A=family(s); deg=max(map(len,A))-1
    ints=[np.r_[np.repeat(-np.inf,deg-len(a)+1),np.sort(np.roots(a[::-1]))] for a in A]
    L=np.max(ints,axis=0)[:-1];U=np.min(ints,axis=0)[1:]
    print(s,'joint',np.all(L<=U+1e-10),'L',L.round(5),'U',U.round(5))
    if s==5:print(A)
```

