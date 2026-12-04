```python
from itertools import product, combinations
from math import prod
import numpy as np

# Reflect the two coordinates to put the puncture over (0,0), then
# translate vertically by a multiple of 3 to put its height at zero.
# Its horizontal phase is immaterial once an intact fibre is partial.
C = [(0,0), (1,0), (0,1), (1,1)]
profiles = [p for p in product(range(2), range(3), range(3), range(3)) if sum(p)==5]
rng = np.random.default_rng(413721)

def run(m, p):
    n = 3*m
    cx, cy = np.array([c for c,a in zip(C,p) for _ in range(a)], dtype=np.int32).T
    levels = [list(combinations(range(int(i==0),m),a)) for i,a in enumerate(p)]
    N = prod(map(len,levels))
    if not N:
        return 0,0,None
    idx = np.arange(N)
    cols = []
    for opts,a in zip(levels,p):
        if a:
            cols.append(np.asarray(opts,dtype=np.int32)[idx % len(opts)])
        idx //= len(opts)
    h = np.column_stack(cols)
    # Intact heights are cy+3*h. At least one intact count must be
    # partial: otherwise precisely three whole fibres would be selected.
    def admissible(K):
        kp = n - K.sum(axis=1)
        return K[(kp>=0)&(kp<m)&((K@cx)%3==0)&((K@cy)%3==0)&
                 np.any((K>0)&(K<m),axis=1)]
    def sieve(K):
        nonlocal h
        for k in K:
            h = h[(h@k + int(k@cy)//3) % m != 0]
            if not len(h):
                break
    for _ in range(3):
        sieve(admissible(rng.integers(0,m+1,size=(12000,5),dtype=np.int32)))
        if not len(h):
            return N,0,None
    # Exhaust all remaining count vectors, not just the sampled ones.
    base = np.indices((m+1,)*4,dtype=np.int32).reshape(4,-1).T
    for last in range(m+1):
        sieve(admissible(np.column_stack((base,np.full(len(base),last,dtype=np.int32)))))
        if not len(h):
            break
    return N,len(h), (None if not len(h) else list(map(int,h[0])))

print("m normalized_six_horizontal_tuples tuples_without_zero_sum", flush=True)
for m in (3,5,7,9,11,13,15):
    total = bad = 0
    for p in profiles:
        N,b,h = run(m,p)
        total += N
        bad += b
        if b:
            print("CANDIDATE m, intact profile in corner order, intact height lifts:",m,p,h,flush=True)
    print(m,total,bad,flush=True)
```
