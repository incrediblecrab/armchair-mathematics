```python
import itertools
from collections import Counter
import numpy as np

# Independent indexed-count check on the remaining affine pair classes.
# Digits are coordinates, least significant first. After translating one
# pair label to zero, the common columns are e_1,...,e_a,0.
extras = {
    5: [
        [162,27,27,27,162], [162,27,27,27,171], [162,27,27,27,189],
        [162,27,27,54,216], [162,27,27,54,81], [162,27,27,162,189],
        [162,27,54,216,216], [162,27,54,81,0], [162,27,162,162,0],
        [162,27,162,189,108], [162,27,162,189,189], [162,54,216,108,189],
        [162,162,162,162,162], [162,162,162,162,0], [162,162,162,162,189],
        [162,162,162,0,81], [162,162,162,0,0], [162,162,0,81,108],
        [0,81,27,27,27], [0,81,27,27,108], [0,81,27,108,108],
        [0,81,81,81,81], [0,81,81,81,0], [0,81,81,108,0],
        [0,81,81,0,135], [0,0,0,0,0], [234,126,153,45,135]
    ],
    4: [[0,27,27,27,0,0], [0,0,0,0,0,0]]
}

def tables(d):
    p = 3**np.arange(d, dtype=np.int32)
    digits = np.arange(3**d, dtype=np.int32)[:, None] // p % 3
    return ((digits[:,None,:]+digits[None,:,:])%3 @ p).astype(np.int32), (-digits%3) @ p

def profiles(b):
    # Sort the remaining quotient vectors after normalizing an independent
    # subfamily to the basis. Every rank-b profile has a representative.
    add, _ = tables(b)
    tails = list(itertools.combinations_with_replacement(range(3**b), 7-b))
    qs = np.column_stack([np.tile(3**np.arange(b), (len(tails),1)), tails])
    sums = np.zeros((len(qs),128),dtype=np.int32)
    for i in range(7):
        n = 1 << i
        sums[:,n:2*n] = add[sums[:,:n],qs[:,i,None]]
    size = np.array([s.bit_count() for s in range(128)])
    return np.column_stack([(sums[:,size==j]==0).sum(axis=1) for j in range(8)])

Q = [profiles(b) for b in range(4)]
print("quotient profiles by rank:", [len(q) for q in Q])
for a, blocks in extras.items():
    add, neg = tables(a)
    results = []
    mincounts = []
    for block in blocks:
        cols = [3**i for i in range(a)] + [0] + block
        assert len(cols)==11
        f = np.zeros((23,3**a),dtype=np.int64)
        f[0,0] = 1
        for g in cols:
            for _ in range(2):
                f[1:] = f[1:] + f[:-1,add[:,neg[g]]]
        assert int(f.sum())==2**22
        # For a quotient-zero singleton subset of size j, at least m[j]
        # indexed paired selections complete it, regardless of its lift.
        m = f[15-np.arange(8)].min(axis=1)
        mincounts.append(m)
        results.append([int((Q[b] @ m).min()) for b in range(8-a)])
    ans = np.array(results)
    print("pair affine dimension",a,"classes",len(blocks))
    print("min indexed paired counts by singleton subset size 0..7:",
          np.min(mincounts,axis=0).tolist())
    print("certified lower bound for F(15,0) by quotient rank:",
          ans.min(axis=0).tolist())
    print("classes attaining bound by quotient rank:", (ans==ans.min(axis=0)).sum(axis=0).tolist())
    assert np.all(ans>0)
```
