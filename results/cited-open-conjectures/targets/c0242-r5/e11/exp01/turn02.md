```python
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from math import isqrt
import numpy as np

n, m = 8215, 4107
fixed = set(range(37)) | {1369, 1370, 2738, 2739} | set(range(4093, m+1))
alias = {2055: 2054, 2056: 2053}
I = sorted(set(range(m+1)) - fixed - alias.keys())
assert len(I) == 4050

def signed(N, last):
    v = 1
    out = []
    for k in range(last+1):
        out.append(v)
        v = -v*(N-k)//(k+1)
    return out

B = signed(n, m)
H = [0] + [-v for v in signed(n-2, m-1)]
for i, j in alias.items():
    B[j] += B[i]
    H[j] += H[i]

rows = []
for p in range(n-37, m, -1):
    if any(p%d == 0 for d in range(2, isqrt(p)+1)):
        continue
    e = bisect_right(I, n-p)
    if not e:
        continue
    # Fold the complete exact rows before reducing; even if an alias is
    # beyond n-p, its contribution there is zero modulo p by Lucas.
    rows.append((p, e, np.array([[B[i]%p, H[i]%p] for i in I[:e]], dtype=np.int32)))
assert rows[-1][1] == len(I)

def sums(C):
    a = np.zeros((1,2), dtype=np.int32)
    for c in C:
        a = np.concatenate((a-c, a, a+c))
    return a

def decode(ids, width):
    out = np.empty((len(ids), width), dtype=np.int8)
    for j in range(width):
        out[:,j] = ids%3-1
        ids = ids//3
    return out

limit = 550000
def join(S, known, C, p):
    g = len(C)
    l = min(range(g+1), key=lambda k: max(3**k, len(S)*3**(g-k)))
    if max(3**l, len(S)*3**(g-l)) > limit:
        return None
    L, R = sums(C[:l]), sums(C[l:])
    keys = (L[:,0]%p)*p + L[:,1]%p
    order = np.argsort(keys)
    keys = keys[order]
    q = (-(known[:,None,0]+R[:,0])%p)*p + (-(known[:,None,1]+R[:,1])%p)
    q = q.ravel()
    lo = keys.searchsorted(q)
    hit = np.flatnonzero(keys[np.minimum(lo,len(keys)-1)] == q)
    if not len(hit):
        return np.empty((0,S.shape[1]+g), dtype=np.int8)
    start = lo[hit]
    cnt = keys.searchsorted(q[hit], side="right")-start
    total = int(cnt.sum())
    if total > 100000:
        return None
    right = np.repeat(hit, cnt)
    offset = np.arange(total) - np.repeat(np.cumsum(cnt)-cnt, cnt)
    left = order[np.repeat(start,cnt)+offset]
    return np.column_stack((S[right//len(R)], decode(left,l), decode(right%len(R),g-l)))

ends = [e for p,e,C in rows]
hist = Counter()
deferred = []
survivors = []
cert = []
for b,t in enumerate(I):
    S = np.ones((1,1), dtype=np.int8)
    end = b+1
    first = bisect_right(ends,b)
    for depth,(p,e,C) in enumerate(rows[first:],1):
        known = S @ C[b:end]
        Snew = join(S, known, C[end:e], p)
        if Snew is None:
            deferred.append((t,p,depth,len(S),e-end))
            cert.append(65535)
            break
        S, end = Snew, e
        if not len(S):
            hist[depth] += 1
            cert.append(p)
            break
        if e == len(I):
            exact = []
            for w in S.tolist():
                if sum(x*B[i] for x,i in zip(w,I[b:])) == 0 and sum(x*H[i] for x,i in zip(w,I[b:])) == 0:
                    exact.append([(i,x) for x,i in zip(w,I[b:]) if x])
            if exact:
                survivors.extend(exact)
            hist["integer"] += 1
            cert.append(0)
            break
    else:
        raise AssertionError(t)

print("normalized first-nonzero branches:", len(I))
print("first empty join counts:", hist)
print("deferred:", len(deferred), "exact folded survivors:", len(survivors))
print("deferred tuples (t, prime, join number, input states, fresh trits):", deferred)
print("exact survivors (independent indices):", survivors[:5])
print("per-branch uint16-LE certificate SHA256 (65535=deferred, 0=integer):",
      sha256(np.array(cert,dtype="<u2").tobytes()).hexdigest())
```
