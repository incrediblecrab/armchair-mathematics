```python
from pathlib import Path
import sys, time
sys.path.insert(0,"/tmp/separator_ctv113vb")
import sep
from collections import Counter
from math import gcd
from functools import lru_cache

src2 = r'''
from sep import *
from collections import Counter

@lru_cache(65536)
def reduce_row(row):
    # Remove a common (1+z) only when every quotient remains nonnegative.
    while True:
        new=[]
        for p in row:
            q,m=divmod(p,Z+1)
            if m or any(c>=Z//2 for c in digits(q)):
                break
            new.append(q)
        else:
            row=tuple(new)
            continue
        break
    ds=[gcd(*digits(p)) if p else 0 for p in row]
    return tuple(p//d if d else 0 for p,d in zip(row,ds)),tuple(ds)

def shapes(rows):
    out={}
    for row,(mult,ex) in rows.items():
        key,d=reduce_row(row)
        if key not in out:
            out[key]=[set(),0,ex]
        out[key][0].add(d)
        out[key][1]+=mult
    return out
'''
path=Path("/tmp/separator_ctv113vb/shape.py")
path.write_text(src2)
import shape
for n,r,s in [(6,3,3),(8,3,3),(6,8,8),(8,4,4),(8,2,6)]:
    for H in (1,2):
        t=time.monotonic()
        rows=sep.records(n,r,s,H)
        shapes=shape.shapes(rows)
        multi=[k for k in shapes if sum(map(bool,k))>=2]
        print("n,r,s,H",n,r,s,H,"signatures, shapes, mixed-shapes",len(rows),len(shapes),len(multi),
              "time",round(time.monotonic()-t,2),flush=True)
        print("mixed max degrees and counts",Counter(max(len(sep.digits(p)) for p in k)-1 for k in multi),
              "top examples",[(tuple(sep.digits(p) for p in k),len(shapes[k][0])) for k in
                              sorted(multi,key=lambda k:-shapes[k][1])[:4]],flush=True)
```
