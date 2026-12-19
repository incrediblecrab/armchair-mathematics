```python
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod
from collections import Counter
from pathlib import Path
import json, tempfile, time
import numpy as np

# Every twelve-point cap profile has at least nine positions with tripling cap 2.
# Classify those nine positions first, allowing equal images and every affine rank.
work = Path(tempfile.mkdtemp(prefix="egz12-"))
print("workspace", work.resolve(), flush=True)
start = time.monotonic()
W = np.array(list(product(range(3), repeat=9)), dtype=np.int16)
W3, W6 = (W[W.sum(1) == j] for j in (3, 6))

def screen(V):
    s3 = W3 @ V % 3
    if np.any(np.all(s3 == (2*V.sum(0)) % 3, axis=1)):
        return "15"  # complement in the 18-term core
    a = W3[(s3 == 0).all(1)]
    if not len(a):
        return "open"
    if any(np.any(np.all(a + v <= 2, axis=1)) for v in a):
        return "3+3"
    b = W6[((W6 @ V) % 3 == 0).all(1)]
    if any(np.any(np.all(b + v <= 2, axis=1)) for v in a):
        return "3+6"
    return "open"

def classify(r):
    n, b, t = 3**r, r+1, 8-r
    pw = 3**np.arange(r, dtype=np.int32)
    V = (np.arange(n)[:,None] // pw) % 3
    H = np.column_stack(((1 - V.sum(1)) % 3, V)).astype(np.int16)
    frame = (0,) + tuple(map(int,pw))
    perms = np.array(list(permutations(range(b))), dtype=np.intp)
    maps = (H[:,perms[:,1:]].transpose(1,0,2) @ pw).astype(np.int16)
    bases = np.array(list(combinations(range(9), b)), dtype=np.intp)
    rest = np.array([sorted(set(range(9))-set(row)) for row in bases], dtype=np.intp)
    J = np.arange(len(bases))
    tables = [np.array([comb(i+j,j+1) for i in range(n)], dtype=np.int64)
              for j in range(t)]
    seen = np.zeros(comb(n+t-1,t), dtype=bool)
    stats, mass, survivors = Counter(), Counter(), []
    for extra in combinations_with_replacement(range(n),t):
        key = sum(int(tables[j][x]) for j,x in enumerate(extra))
        if seen[key]:
            continue
        pts = np.array(frame+extra)
        # Simultaneously reduce each prospective homogeneous affine basis to I.
        M = np.concatenate((H[pts[bases]].transpose(0,2,1),
                            H[pts[rest]].transpose(0,2,1)),axis=2).copy()
        ok = np.ones(len(bases),dtype=bool)
        for k in range(b):
            piv = k+(M[:,k:,k]!=0).argmax(axis=1)
            ok &= (M[J,piv,k]!=0)
            tmp = M[J,piv,:].copy()
            M[J,piv,:] = M[:,k,:]
            M[:,k,:] = tmp
            M[:,k,:] = M[:,k,:]*M[:,k,k,None] % 3
            f = M[:,:,k].copy()
            f[:,k]=0
            M = (M-f[:,:,None]*M[:,None,k,:]) % 3
        coords = (M[ok,1:,b:].transpose(0,2,1) @ pw).astype(np.intp)
        charts = np.sort(maps[:,coords],axis=2)
        keys = sum(table[charts[:,:,j]] for j,table in enumerate(tables))
        stab = int(np.count_nonzero(keys == key))*prod(factorial(f) for f in Counter(extra).values())
        assert stab and factorial(9)%stab == 0
        seen[keys] = True
        status = screen(V[pts])
        stats[status] += 1
        mass[status] += factorial(9)//stab
        if status=="open":
            survivors.append(list(map(int,pts)))
    gaussian = prod(3**(8-i)-1 for i in range(r))//prod(3**(r-i)-1 for i in range(r))
    assert seen.all() and sum(mass.values()) == gaussian, (r,mass,gaussian)
    (work/f"core{r}.json").write_text(json.dumps(survivors))
    print("rank",r,"classes",dict(stats),"labelled",dict(mass),
          "orbit mass verified",gaussian,"elapsed",round(time.monotonic()-start,1),flush=True)

for r in range(6):
    classify(r)
```
