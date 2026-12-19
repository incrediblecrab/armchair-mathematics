```python
from itertools import combinations_with_replacement, product
from collections import Counter
import numpy as np

sizes = (11, 8, 8, 7)
patterns = [p for p in product(*(range(0, m+1, 2) for m in sizes))
            if sum(p) == 18 and (p[1]+p[3]) % 3 == (p[2]+p[3]) % 3 == 0]
print("Even fibre selections with ternary sum zero:", patterns, flush=True)

# For even selections, translating all binary labels in any one fibre
# preserves its XOR sumsets. Independently choose affine coordinates in
# that fibre, so the support contains 0,1,2,...,2**(r-1) (basis powers).
perm = []
for v in range(16):
    t = [0]*65536
    for s in range(1,65536):
        bit = s & -s
        t[s] = t[s ^ bit] | (1 << ((bit.bit_length()-1) ^ v))
    perm.append(t)

def add(f, v):
    t = perm[v]
    return (1,) + tuple(b | t[a] for a,b in zip(f, f[1:]+(0,)))

def profiles(m):
    used = sorted({p[sizes.index(m)] for p in patterns})
    # The two size-8 fibres have identical sets of lengths by symmetry.
    bins = {}
    for r in range(5):
        seed = (0,) + tuple(1 << i for i in range(r))
        f = (1,)
        for v in seed:
            f = add(f,v)
        def walk(f, extra, low):
            if len(f) == m+1:
                key = tuple(f[j] for j in used)
                if key not in bins:
                    bins[key] = seed + extra
                return
            for v in range(low,1 << r):
                walk(add(f,v), extra+(v,), v)
        walk(f, (), 0)
    return used, bins

def leq(a,b):
    return all((x & y) == x for x,y in zip(a,b))

catalog = {}
for m in sorted(set(sizes)):
    js, bins = profiles(m)
    minimal = []
    for key in sorted(bins, key=lambda a: sum(t.bit_count() for t in a)):
        if not any(leq(other,key) for other in minimal):
            minimal.append(key)
    catalog[m] = js, bins, minimal
    print("m",m,"lengths",js,"distinct normalized sumset profiles",len(bins),
          "undominated",len(minimal), flush=True)
    zh = Counter(tuple(j for j,mask in zip(js,key) if mask & 1) for key in minimal)
    print("undominated by available even zero lengths:",sorted(zh.items()),flush=True)

choices = []
for m in sizes:
    js, bins, minimal = catalog[m]
    choices.append(sorted({tuple(j for j,mask in zip(js,k) if mask & 1) for k in minimal}))
surv = [c for c in product(*choices)
        if not any(all(j in z for j,z in zip(p,c)) for p in patterns)]
print("zero-length signatures, distinct tuples:", np.prod(list(map(len,choices))),
      "unresolved by combining within-fibre zeros:",len(surv))
print("first unresolved tuples:",surv[:4])
```
