```python
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

# h degrees below are shifted by N. H=B+m, with m=t on the left,
# m=r on the right. j is the number of primed factors at endpoint 3 or 8.
@lru_cache(None)
def side(m, K):
    keys = [(A, H-m) for A in range(-K, m+1) for H in range(K+1)]
    S = np.zeros((K+1, len(keys), min(K,m)+1), dtype=np.int64)
    for j in range(min(K,m)+1):
        for i in range(K-j+1):
            for u in range(j+1):
                w = comb(K-j,i)*comb(j,u)
                for l in range(i+1):
                    v = w*comb(i,l)
                    for k in range(m-u+1):
                        A, H = k-i, u+l
                        S[i+u,(A+K)*(K+1)+H,j] += v*comb(m-u,k)
    return keys, S

def examine(r,s,t,K):
    N = r+s+t
    kl,L = side(t,K)
    kr,R = side(r,K)
    W = np.zeros((L.shape[2],R.shape[2]),dtype=np.int64)
    mass = 0
    for j in range(W.shape[0]):
        for x in range(W.shape[1]):
            y = K-j-x
            if 0 <= y <= s:
                w = comb(t,j)*comb(r,x)*comb(s,y)
                W[j,x] = w
                mass += w*2**(t-j+r-x)*9**K
    assert mass <= 11**N < 2**63
    js = np.flatnonzero(W.any(axis=1))
    xs = np.flatnonzero(W.any(axis=0))
    L = L[:,:,js]
    R = R[:,:,xs]
    li = np.flatnonzero(L.any(axis=(0,2)))
    ri = np.flatnonzero(R.any(axis=(0,2)))
    LW = np.ascontiguousarray(L[:,li,:] @ W[np.ix_(js,xs)])
    RT = np.ascontiguousarray(R[:,ri,:].transpose(0,2,1))
    V = np.zeros((2*K+1,len(li),len(ri)),dtype=np.int64)
    for i in range(K+1):
        V[i:i+K+1] += LW[i] @ RT
    assert int(V.sum()) == mass

    pos = V > 0
    seen = np.logical_or.accumulate(pos,axis=0)
    later = np.logical_or.accumulate(pos[::-1],axis=0)[::-1]
    holes = seen & later & ~pos
    dif = np.diff(V,axis=0)
    rises_after_drop = (dif > 0) & np.logical_or.accumulate(dif < 0,axis=0)
    T = V if int(V.max()) <= 2147483647 else V.astype(object)
    mid = T[1:-1]**2
    prod = T[:-2]*T[2:]
    bad = mid < prod
    for label,mask,shift in [('log-concavity',bad,1),
                             ('unimodality',rises_after_drop,0),
                             ('internal zero',holes,0)]:
        if mask.any():
            i,l,g = map(int,np.argwhere(mask)[0])
            A,B = kl[li[l]]
            D,E = kr[ri[g]]
            print('WITNESS',label,'(r,s,t,K)=',(r,s,t,K),
                  '(A,B,C,D,E,F)=',(A,B,-K-A-B,D,E,-K-D-E),
                  'q=',i+shift-N,'slice starting q=',-N,
                  V[:,l,g].tolist(),flush=True)
            raise SystemExit
    return (int(pos.any(axis=0).sum()), int((prod>0).sum()),
            int(((prod>0)&(mid==prod)).sum()), int((mid<2*prod).sum()),
            int(pos.sum(axis=0).max()))

start = monotonic()
for N in range(1,13):
    total = [0]*4
    longest = cases = 0
    for r in range(N+1):
        for t in range(min(r,N-r)+1):  # rotation by five interchanges r and t
            s = N-r-t
            for K in range(N+1):
                ans = examine(r,s,t,K)
                total = [a+b for a,b in zip(total,ans[:4])]
                longest = max(longest,ans[4])
            cases += 1
            if monotonic()-start > 260:
                print('Time guard; last completed (r,s,t)=',(r,s,t),flush=True)
                raise SystemExit
    print('N, power triples up to symmetry, nonzero h-slices, positive-neighbor '
          'tests, equalities, ratios below 2, longest support:',
          N,cases,*total,longest,flush=True)
```
