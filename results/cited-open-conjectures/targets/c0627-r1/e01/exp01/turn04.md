```python
import numpy as np
from collections import Counter

# Test the sharper bound: for every heavy-mark position the first
# successful number of copies is at most q-min(m), even if q-min(m)
# is smaller than the guaranteed heavy-mark cap.
q, r = 16, 5
target = r*q
for deficits in ((3,3,2,2,2), (7,2,2,1,0), (8,4,0,0,0),
                 (2,1,9,0,0), (12,0,0,0,0)):
    m = q-1-np.array(deficits)
    D = sum(deficits)
    b, c = D+(r+1)//2, D+(r-1)//2
    assert b < q and 2*sum(m)+b+c == r*(2*q-1)
    bound = q-int(min(m))
    hist = Counter()
    for start in range(0,q**r,8192):
        v = np.arange(start,min(start+8192,q**r))
        p = np.column_stack([(v//q**j)%q for j in range(r-1)])
        alpha = (v//q**(r-1))%q
        z = np.empty((len(v),r),dtype=np.int64)
        z[:,1:] = -p % q
        z[:,0] = (2*alpha-1-z[:,1:].sum(axis=1)) % q
        live = np.arange(len(v))
        for s in range(1,bound+1):
            if not len(live):
                break
            u = s*z[live] % q
            d = np.where(2*u <= q,u,u-q)
            alt = np.where(d >= 0,d-q,d+q)
            valid = np.all(abs(d) <= m,axis=1)
            rem = target+s*(2*alpha[live]-1)-d.sum(axis=1)
            assert np.all(rem % q == 0)
            flip = (rem//q) % 2 != 0
            # The cheapest parity correction flips exactly one lift.
            penalty = np.where(abs(alt)<=m,abs(alt)-abs(d),10000)
            j = penalty.argmin(axis=1)
            rows = np.arange(len(live))
            valid &= ~flip | (penalty[rows,j] < 10000)
            f = rows[flip & valid]
            d[f,j[f]] = alt[f,j[f]]
            B = abs(d).sum(axis=1)
            L = target-s
            valid &= B <= min(L,2*sum(m)-L)

            # Reconstruct a subsequence and check the original coordinates,
            # not just the residue/lift criterion, for every positive result.
            g = live[valid]
            w = d[valid]
            lo, hi = np.maximum(0,w), np.maximum(0,-w)
            left = L-(lo+hi).sum(axis=1)
            assert np.all((left >= 0) & (left%2 == 0))
            left //= 2
            for i in range(r):
                add = np.minimum(left,m[i]-np.maximum(lo[:,i],hi[:,i]))
                lo[:,i] += add
                hi[:,i] += add
                left -= add
            assert np.all(left==0) and np.all(lo<=m) and np.all(hi<=m)
            assert np.all((lo+hi).sum(axis=1)+s==target)
            assert np.all((lo[:,1:]-hi[:,1:]+s*p[g])%q==0)
            assert np.all((hi.sum(axis=1)+s*alpha[g])%q==0)
            hist[s] += len(g)
            live = live[~valid]
        assert not len(live), (deficits,int(v[live[0]]))
    assert sum(hist.values())==q**r and hist[bound]>0
    print(dict(q=q,r=r,deficits=deficits,mark_caps=(b,c),
               first_success={s:n for s,n in sorted(hist.items()) if n},
               worst_first_success=bound,verified=sum(hist.values())),flush=True)
```
