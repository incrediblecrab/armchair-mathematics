```python
from itertools import combinations_with_replacement, product
import numpy as np

def profiles(L, n):
    def rec(i, left, prefix):
        if i == len(L) - 1:
            if 0 <= left <= L[i]:
                yield prefix + (left,)
            return
        for k in range(max(0, left - sum(L[i+1:])), min(left, L[i]) + 1):
            yield from rec(i + 1, left - k, prefix + (k,))
    return np.array(list(rec(0, n, ())), dtype=np.int32)

def direct_count(n, L, a, h):
    A = {((int(x) + 2*j) % n, int(y)) for l,x,y in zip(L,a,h) for j in range(l)}
    assert len(A) == 2*n + 1
    d = np.zeros((n+1,n,n), dtype=np.int64)
    d[0,0,0] = 1
    for x,y in sorted(A):
        d[1:] += np.roll(d[:-1], (x,y), axis=(1,2))
    return int(d[n,0,0])

def search(n, shapes):
    m = n//2
    f = len(shapes[0])
    H = np.zeros((n**(f-1),f), dtype=np.int16)
    H[:,1:] = np.indices((n,)*(f-1), dtype=np.int16).reshape(f-1,-1).T
    tested = fringe = offset_checks = 0
    for L in shapes:
        K = profiles(L,n)
        W = (K*(np.array(L)-K)).sum(axis=1)
        ix = np.argsort(-W, kind="stable")
        K,W = K[ix],W[ix]
        B = (K*(K-1)//2).sum(axis=1)
        # Full fibres have no phase. A common even translation fixes one partial phase.
        free = [i for i,l in enumerate(L) if l<m][1:]
        for tail in product(range(2),repeat=f-1):
            p = np.array((0,)+tail, dtype=np.int32)
            if any(L[i]==L[i+1] and p[i]>p[i+1] for i in range(f-1)):
                continue
            keep = np.ones(len(H),dtype=bool)
            for i in range(f):
                for j in range(i+1,f):
                    if p[i]==p[j]:
                        keep &= (H[:,i]<H[:,j]) if L[i]==L[j] else (H[:,i]!=H[:,j])
            h = H[keep]
            tested += len(h)
            P = K @ p
            even = (P%2 == 0)
            for k in K[even & (W>=m-1)]:
                if not len(h):
                    break
                h = h[(h @ k)%n != 0]
            fringe += len(h)
            if not len(h):
                continue
            C = B + P//2
            low = even & (W<m-1)
            fixed = np.all(K[:,free]%m==0, axis=1)
            for k in K[low & fixed & ((-C)%m<=W)]:
                if not len(h):
                    break
                h = h[(h @ k)%n != 0]
            if not len(h):
                continue
            U = np.array(list(product(range(m), repeat=len(free))),dtype=np.int32).reshape(m**len(free),len(free))
            movable = low & ~fixed
            km = K[movable]
            good = (-(U @ km[:,free].T + C[movable]))%m <= W[movable]
            for heights in h:
                ok = np.any(good[:,(km @ heights)%n==0],axis=1)
                offset_checks += len(U)
                if not ok.all():
                    a = p.copy()
                    a[free] += 2*U[np.flatnonzero(~ok)[0]]
                    count = direct_count(n,L,a,heights)
                    assert count == 0
                    print("COUNTEREXAMPLE n,L,a,h,exact_subset_count:",n,L,a.tolist(),heights.tolist(),count,flush=True)
                    return False
    print("n,f,shapes,normalized_projected_cases,no_saturated_witness,individual_phase_checks,counterexamples:",
          n,f,len(shapes),tested,fringe,offset_checks,0,flush=True)
    return True

for n in (4,6,8,10,12,14):
    m = n//2
    five = [s[::-1] for s in combinations_with_replacement(range(1,m+1),5) if sum(s)==2*n+1]
    if not search(n,five):
        break
    if n%4==0:
        t = n//4
        six = [tuple(sorted((2*t,2*t,t,t,t,t+1),reverse=True))]
        if not search(n,six):
            break
```
