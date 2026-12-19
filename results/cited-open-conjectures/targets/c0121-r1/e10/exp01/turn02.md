```python
from pathlib import Path
import sys, time
sys.path.insert(0,"/tmp/a11_ptolemy_8botl7n0")
from bridge import *
from fractions import Fraction
locs=list(product(range(2),repeat=3))
for m in [(1,1,1),(1,2,1),(2,1,1),(1,1,2)]:
    t0=time.monotonic()
    # An upper bound for every coefficient, including intermediates:
    # at z=1 and all other variables 1, bound each arc by its largest
    # value over all half seeds, and each crossing by the Ptolemy sum.
    vs={(a,b):max(sum(sum(coeffs(x)) for x in arcset(t)(a,b).values())
                  for t in range(132))
        for a,b in {(a,b) for i in (1,3,5) for a,b in [(0,i),(i,7),(i,i+2)]}}
    bound=prod((2*vs[0,i]*vs[i,7])**n for i,n in zip((1,3,5),m))*prod(vs[i,i+2]**2 for i in (1,3,5))
    assert bound < B and 2*sum(m)+6 < 512
    F,w=types(m,locs)
    print("m",m,"half rows",sum(F.values()),"types",len(F),"bound bits",bound.bit_length(),flush=True)
    stats,r=join(m,F,F)
    print(stats,"best mixed ratio",None if r is None or r[0]=='BAD' else Fraction(r[0],r[1]),"seconds",round(time.monotonic()-t0,2),flush=True)
    describe(m,r,w,w)
    if r and r[0]=='BAD': break
    normalize.cache_clear()
    coeffs.cache_clear()
```
