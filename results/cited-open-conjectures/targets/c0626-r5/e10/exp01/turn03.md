```python
import itertools as it
import shutil
import numpy as np
from collections import Counter

# H=[I|M], B=-M. Factor B=UV, with U of full column rank and V
# of full row rank. Permuting coordinates on either side is harmless.
# No vector is identified with its negative.
def screen(r):
    pts = np.array(list(it.product(range(3), repeat=r)), dtype=np.int16).reshape(3**r,r)
    q = len(pts)
    pw = np.array([3**i for i in reversed(range(r))], dtype=np.int16)
    ind = lambda v: np.asarray(v) @ pw
    ids = list(it.combinations_with_replacement(range(q),7))
    A = np.array(ids, dtype=np.int16)
    if r:
        # Nonspanning iff a nonzero functional vanishes on all seven entries.
        for h in pts[1:]:
            if next(t for t in h if t) == 1:
                A = A[np.any((pts@h%3)[A] != 0, axis=1)]
    perm = []
    for flat in it.product(range(3), repeat=r*r):
        T = np.array(flat, dtype=np.int16).reshape(r,r)
        img = ind(pts@T%3)
        if len(set(img.tolist())) == q:
            perm.append(img)
    perm = np.array(perm)
    seen = set()
    Ureps = []
    for row in A:
        key = tuple(row.tolist())
        if key not in seen:
            Ureps.append(row)
            seen.update(map(tuple,np.sort(perm[:,row],axis=1).tolist()))
    assert len(seen) == len(A)

    # P[v,p,h] is the number of input words y with Vy=p, W(y)=h.
    # All entries and all subsequent comparisons are exact integers.
    P = np.zeros((len(A),q,15),dtype=np.int16)
    P[:,0,0] = 1
    ix = np.arange(len(A))[:,None]
    shifts = ind((pts[None,:,:]-pts[:,None,:])%3)
    neg = ind(-pts%3)
    for col in A.T:
        old = P
        P = old.copy()
        P[:,:,1:] += old[ix,shifts[col],:-1]
        P[:,:,2:] += old[ix,shifts[neg[col]],:-2]
    assert np.all(P.sum(axis=(1,2)) == 2187)
    weights = (pts@pts.T)%3
    best, zeros, best_pair = 2188, 0, None
    hist = Counter()
    for u in Ureps:
        w = weights[u].sum(axis=0)
        h = np.arange(15)
        bad = ((w[:,None]+h == 14) | (w[:,None]+h == 15))
        i,j = np.where(bad)
        counts = P[:,i,j].sum(axis=1)
        zeros += int(np.count_nonzero(counts==0))
        v = int(counts.argmin())
        hist[int(counts[v])] += 1
        if counts[v] < best:
            best, best_pair = int(counts[v]), (u.copy(),A[v].copy())
    u,v = best_pair
    B = pts[u] @ pts[v].T % 3
    Y = np.array(list(it.product(range(3),repeat=7)),dtype=np.int16)
    W = Y.sum(axis=1)+(Y@B.T%3).sum(axis=1)
    n14,n15 = (int(np.count_nonzero(W==s)) for s in (14,15))
    assert n14+n15 == best
    print('rank',r,'output orbit reps',len(Ureps),'input multisets',len(A),
          'profile pairs',len(Ureps)*len(A),'avoiders',zeros,
          'min bad words',best,'example (#14,#15)',(n14,n15),
          'minima by output orbit',sorted(hist.items()),flush=True)
    print('example rows of M=-B:', [''.join(map(str,row)) for row in (-B%3).tolist()])
    if zeros:
        H = np.column_stack((np.eye(7,dtype=int),-B%3))
        terms = np.vstack((np.repeat(H.T,2,axis=0),np.zeros((1,7),dtype=int)))
        F = np.zeros((16,)+(3,)*7,dtype=np.int64)
        F[(0,)+(0,)*7] = 1
        for g in terms:
            F[1:] += np.roll(F[:-1],tuple(map(int,g)),axis=tuple(range(1,8)))
        print('full indexed F(15,0)=',int(F[(15,)+(0,)*7]))
        assert F[(15,)+(0,)*7] == 0
    return zeros

print('compiler availability for larger exact searches:',
      {c:shutil.which(c) for c in ('g++','clang++')},flush=True)
for r in range(3):
    if screen(r):
        break
```
