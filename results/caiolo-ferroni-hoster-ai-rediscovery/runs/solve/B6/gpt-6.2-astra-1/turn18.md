```python
from math import comb
from itertools import permutations
import numpy as np

# Are the two bases that arise one step beyond paving mutually compatible?
for n in range(3,10):
    A=np.zeros((n,(n+3)//2),dtype=int)
    B=A.copy()
    for p in permutations(range(n)):
        D=sum(1<<i for i in range(n-1) if p[i]>p[i+1])
        if D&(D<<1):continue
        A[p[0],D.bit_count()]+=1
        if not (D&1): B[p[0],1+D.bit_count()]+=1
    bad=[]
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            if not any(b):continue
            for scale in [0.01,0.1,0.3,1,3,10,100,1000]:
                if max(abs(x.imag) for x in np.roots((a+b*scale)[::-1]))>1e-8:
                    bad.append((i,j,scale));break
    print(n,"bad pairs",bad[:8])
```

