```python
import itertools, math
import numpy as np
import scipy, sympy as sp
from importlib.util import find_spec
print({p:bool(find_spec(p)) for p in ['cvxpy','clarabel','cvxopt','scs']})
for k in range(1,6):
    al=[a for a in itertools.product(range(k+1),repeat=3) if sum(a)==k]
    blocks={}
    for i,a in itertools.product(range(3),al):
        if a[i]+a[(i+1)%3]:
            key=tuple((a[j]+(i==j))%2 for j in range(3))
            blocks.setdefault(key,[]).append((i,a))
    print(k,[len(v) for v in blocks.values()])
``` 

