```python
from itertools import product
from collections import Counter
import numpy as np

def mask_orbits(n,perms,allowed=None):
    """Orbits on subsets of n points under the supplied generators."""
    masks=np.arange(1<<n,dtype=np.uint32)
    tables=[]
    for p in perms:
        tab=np.zeros(1<<n,dtype=np.uint32)
        for i,j in enumerate(p):
            k=1<<i
            tab[k:2*k]=tab[:k]+(1<<j)
        tables.append(tab)
    # Merge every edge by iterated minimum-label propagation with compression.
    ids=masks.copy()
    while True:
        orig=ids.copy()
        for tab in tables:ids=np.minimum(ids,ids[tab])
        ids=ids[ids]
        if np.array_equal(ids,orig):break
    return np.flatnonzero(ids==masks)
# Fix a hyperplane W. GL(4,2) acts on its 15 points.
def rotate(x):return ((x<<1)&15)+(x>>3)
def transvection(x):return x^((x&1)<<1)
inside=mask_orbits(15,[[f(x)-1 for x in range(1,16)] for f in (rotate,transvection)])
# The kernel of restriction to W acts by translations on its 16-point complement.
outside=mask_orbits(16,[[x^(1<<i) for x in range(16)] for i in range(4)])
print(len(inside),len(outside),len(inside)*len(outside))
print("inside sizes",Counter(int(x).bit_count() for x in inside))
```

