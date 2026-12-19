```python
import itertools as it
import time
from functools import lru_cache
import numpy as np

# Independent twists, r=10. Exhaust coefficient lists that are constant
# except possibly in one row, modulo scaling U,V and interchanging them.
# Require both coefficient lists nonzero and at most six core row types
# (u,v,a,b). Test *all* W, a superset of those allowed by the hypothesis.
r, m, q = 10, 21, 3**10
F = range(3)
p = 3**np.arange(r, dtype=np.int64)
half = 3**5
small = np.arange(half, dtype=np.int32)
dig = small[:,None] // p[:5] % 3
addtab = (((dig[:,None,:]+dig[None,:,:]) % 3) @ p[:5]).astype(np.int32)
def add(x,y):
    return addtab[x%half,y%half] + half*addtab[x//half,y//half]
idx = np.arange(q, dtype=np.int32)
neg = add(idx,idx)
def digits(x):
    return (x//p%3).tolist()

def layers(ab):
    A = np.zeros((3,3,1), dtype=np.uint64)
    A[0,0,0] = 1
    for a,b in ab:
        size = A.shape[-1]
        B = np.zeros((3,3,3*size), dtype=np.uint64)
        for y,z in it.product(range(2),repeat=2):
            t = y+z
            T = np.roll(A,(a*y,b*z),axis=(0,1))
            for c in F:
                B[:,:,c*size:(c+1)*size] |= T << (t+(t-c)%3)
        A = B
    return ((A.reshape(9,q) >> m)&1).astype(bool), ((A.reshape(9,q) >> (m-1))&1).astype(bool)

# Enumerate orbits under permutations of the common-coefficient rows.
@lru_cache(None)
def representatives(exception):
    n = r-int(exception)
    rr = np.array(list(it.combinations_with_replacement(range(9),n)),dtype=np.int8)
    rr = rr[1+np.count_nonzero(np.diff(rr,axis=1),axis=1) <= 6-int(exception)]
    u = ((rr//3) @ p[:n]).astype(np.int32)
    v = ((rr%3) @ p[:n]).astype(np.int32)
    if exception:
        u = np.concatenate([u + int(p[n])*(t//3) for t in range(9)])
        v = np.concatenate([v + int(p[n])*(t%3) for t in range(9)])
    ok = (u!=0)&(v!=0)&(u!=v)&(u!=neg[v])
    u,v = u[ok],v[ok]
    uv, umv = add(u,v),add(u,neg[v])
    return np.array([np.zeros_like(u),v,neg[v],u,uv,umv,neg[u],neg[umv],neg[uv]])

patterns = [((1,1),None)]
patterns += [((1,1),e) for e in [(0,0),(0,1),(0,2),(1,2),(2,2)]]
patterns += [((1,0),(a,1)) for a in F]
patterns += [((0,0),(1,1))]
print("common exception | independent core orbits, cores missing m, processed missing cores, (core,W) holes",flush=True)
for common,exc in patterns:
    ab = [common]*r if exc is None else [common]*(r-1)+[exc]
    odd,even = layers(ab)
    corr = representatives(exc is not None)
    survivors = np.flatnonzero(~np.logical_or.reduce([odd[s,corr[s]] for s in range(9)]))
    # For each missing core, intersect the nine exact missing-W sets,
    # starting with the smallest rather than enumerating W selections.
    miss = [np.flatnonzero(~e).astype(np.int32) for e in even]
    order = sorted(range(9), key=lambda s:len(miss[s]))
    start = time.monotonic()
    done = holes = 0
    candidate = None
    for j in survivors:
        c = corr[:,j]
        s = order[0]
        w = add(miss[s],neg[c[s]])
        for s in order[1:]:
            if not len(w): break
            w = w[~even[s,add(w,c[s])]]
        done += 1
        holes += len(w)
        if len(w):
            for x in w:
                U,V,W = digits(int(c[3])),digits(int(c[1])),digits(int(x))
                if len(set(zip(U,V,W,*zip(*ab)))) <= 6:
                    candidate = (ab,U,V,W)
                    break
        if candidate is not None or (done%16==0 and time.monotonic()-start>19):
            break
    print(common,exc,"|",corr.shape[1],len(survivors),done,holes,flush=True)
    if candidate is not None:
        print("CANDIDATE ab,U,V,W:",candidate,flush=True)
        break
```
