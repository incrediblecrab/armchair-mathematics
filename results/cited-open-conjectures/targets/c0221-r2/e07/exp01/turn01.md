```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="g35-standard-"))
(work / "base.py").write_text(r'''
from itertools import product, permutations
from functools import lru_cache
from math import factorial, prod

p = 65537

def shapes(n, cap=None, length=5):
    if n == 0:
        yield (0,)*length
    elif length:
        for i in range(min(n, n if cap is None else cap), 0, -1):
            for tail in shapes(n-i, i, length-1):
                yield (i,)+tail

@lru_cache(None)
def below(t):
    return tuple(product(*(range(t[i+1], t[i]+1) for i in range(len(t)-1))))

@lru_cache(None)
def gl3source(v):
    return tuple(((x,),u,v) for u in below(v) if (sum(v)-sum(u))%3 == 0
                 for x in range(u[1],u[0]+1) if x%3 == (sum(u)-x)%3 == 0)

def source_groups(lam):
    for u in below(lam):
        if (sum(lam)-sum(u))%3 != 2:
            continue
        for v in below(u):
            if (sum(u)-sum(v))%3 == 1 and gl3source(v):
                yield u,v

@lru_cache(None)
def pdim(v):
    # Only weight (h,h,h) can contribute to the 3-cycle trace.
    # The unfiltered trace is the Weyl alternant at (1,omega,omega^2).
    ex = tuple((v[i]+2-i)%3 for i in range(3))
    tr = 0
    if sum(v)%9 == 0 and len(set(ex)) == 3:
        tr = (-1)**sum(ex[i]<ex[j] for i in range(3) for j in range(i+1,3))
    k,rem = divmod(len(gl3source(v))-tr,3)
    assert rem == 0
    return k

def blocks(n):
    for lam in shapes(n):
        if lam[2]:
            yield lam, sum(pdim(v) for u,v in source_groups(lam))
''')
exec((work / "base.py").read_text())
print("WORK", work)
for n in (15,18):
    b = list(blocks(n))
    print("N, shapes, nonempty, projected columns, largest:", n,len(b),
          sum(bool(c) for _,c in b), sum(c for _,c in b),
          sorted(b,key=lambda t:-t[1])[:8])
    print("by length:", [(s, sum(1 for l,c in b if len(tuple(filter(None,l)))==s),
                          sum(c for l,c in b if len(tuple(filter(None,l)))==s)) for s in (3,4,5)])
```
