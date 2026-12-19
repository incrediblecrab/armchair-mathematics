```python
from pathlib import Path
import tempfile, shutil, importlib.util
from functools import cache
from math import comb
from collections import Counter
from itertools import accumulate

root = Path(tempfile.mkdtemp(prefix="mac13-", dir=".")).resolve()
print("work directory:", root)
print("optional accelerators:", {x:bool(importlib.util.find_spec(x)) for x in ("flint","gmpy2","numba")}, "C++:", shutil.which("c++"))
core = r'''
from functools import cache
from itertools import accumulate
from math import comb
from collections import Counter
@cache
def parts(n, w=13):
    if n==0: return ((),)
    return tuple((a,)+b for a in range(min(n,w),0,-1) for b in parts(n-a,a))
P=parts(13)
def dom(a,b):
    return all(x>=y for x,y in zip(accumulate(a+(0,)*len(b)),accumulate(b)))
def comp(a,w,N):
    return tuple(x for x in (w-i for i in reversed(a+(0,)*(N-len(a)))) if x)
oldcomp=set()
for n in range(1,13):
    for a in parts(n):
        for b in parts(n):
            if a[0]*len(b)==13+n and dom(a,b):
                oldcomp.add((comp(a,a[0],len(b)),comp(b,a[0],len(b))))
pairs=[(a,b) for a in P for b in P if dom(a,b)]
uncovered=[(a,b) for a,b in pairs if len(a)<len(b) and (a,b) not in oldcomp]
def stat(a): return sum(i*v for i,v in enumerate(a))
def arms(a): return sum(comb(v,2) for v in a)
'''
(root/"core.py").write_text(core)
exec(core)
print("partitions, dominated, equal length, old complements, uncovered:",len(P),len(pairs),
      sum(len(a)==len(b) for a,b in pairs),len(oldcomp),len(uncovered))
for which in ("largest","smallest"):
    tails=set()
    for a in P:
        while a:
            tails.add(a)
            a=a[1:] if which=="largest" else a[:-1]
    trans=sum(comb(13,sum(a))*comb(sum(a),a[0 if which=="largest" else -1]) for a in tails)
    states=sum(comb(13,sum(a)) for a in tails)
    print("HHL subset DP",which,"states",states,"transitions per shape",trans)
print("uncovered by source length:",sorted(Counter(len(a) for a,b in uncovered).items()))
```
