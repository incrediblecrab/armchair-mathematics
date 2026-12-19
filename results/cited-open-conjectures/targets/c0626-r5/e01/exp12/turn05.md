```python
import numpy as np

def columns(keys, w):
    powers = 3**np.arange(w-1, dtype=np.int32)
    C = np.empty((len(keys), w), dtype=np.int32)
    C[:, 1:] = (keys[:, None] // powers) % 3
    C[:, 0] = (1 - C[:, 1:].sum(axis=1)) % 3
    return C

def orbit_reps17():
    r = 17
    i = np.arange(r)
    actions = np.array([(u*i+a) % r for u in range(1,r) for a in range(r)])
    weights = np.r_[0, 3**np.arange(r-1, dtype=np.int32)]
    enc = np.empty(actions.shape, dtype=np.int32)
    np.put_along_axis(enc, actions, np.broadcast_to(weights, actions.shape), axis=1)
    enc = np.ascontiguousarray(enc.T)
    seen = np.zeros(3**16, dtype=bool)
    reps = []
    for start in range(0, len(seen), 1024):
        keys = np.flatnonzero(~seen[start:start+1024]).astype(np.int32) + start
        if not len(keys):
            continue
        orb = columns(keys,r) @ enc
        keep = (orb.min(axis=1) == keys)
        if keep.any():
            reps.append(keys[keep])
        seen[orb] = True
    reps = np.concatenate(reps)
    # Burnside: 16 nonidentity translations; other maps have one fixed
    # index and 16/d cycles, where the multiplier has order d.
    expected = (3**16 + 16 + 17*(3**8 + 2*3**4 + 4*3**2 + 8*3)) // 272
    assert seen.all() and len(reps) == expected
    return reps

def cover(r, w, keys):
    # Randomness only orders trial witnesses. Every accepted hit verifies
    # exact integer length and all zero-sum equations, not a sampled count.
    rng = np.random.default_rng(20261204+r)
    bank = rng.integers(0,3,size=(1024,r),dtype=np.int16)
    shifts = np.ascontiguousarray(np.array([[np.roll(y,j) for j in range(w)] for y in bank]))
    hist = np.zeros(len(bank)+1, dtype=np.int64)
    missed = []
    for start in range(0,len(keys),8192):
        chunk = keys[start:start+8192]
        C = columns(chunk,w).astype(np.int16)
        for t,(y,B) in enumerate(zip(bank,shifts)):
            if not len(C):
                break
            X = (-C @ B) % 3
            hit = (X.sum(axis=1) + y.sum() == 2*r+2)
            hist[t] += np.count_nonzero(hit)
            C, chunk = C[~hit], chunk[~hit]
        hist[-1] += len(chunk)
        if len(chunk) and len(missed)<4:
            missed.extend(chunk[:4-len(missed)].tolist())
    assert hist.sum() == len(keys)
    last = np.flatnonzero(hist[:-1])
    print("r,width,seeds or reps,uncovered after 8/32/128/1024 trials,largest first-hit index:",
          r,w,len(keys),[int(hist[j:].sum()) for j in (8,32,128,1024)],int(last[-1])+1,flush=True)
    if missed:
        print("unresolved first columns (NOT zero certificates):",columns(np.array(missed),w).tolist(),flush=True)
    return int(hist[-1])

keys = orbit_reps17()
print("rank 17 affine-index orbits, expanded column-sum-one first columns:",len(keys),3**16,flush=True)
miss = cover(17,17,keys)

# Width 13 also includes every narrower band by padding with zeros.
# The odd ranks not covered by the interval proof (r >= 3*w-1) are
# 5,11,17,23,29,35. Full rank-5 and rank-11 circulants were settled above.
keys = np.arange(3**12,dtype=np.int32)
for r in (23,29,35):
    miss += cover(r,13,keys)
print("total unresolved representatives or seeds in these four searches:",miss)
```
