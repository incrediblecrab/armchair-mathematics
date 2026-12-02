```python
from math import comb
from time import monotonic
from collections import defaultdict
import numpy as np
from sympy import primerange

n = 8194
top = 8500
primes = set(map(int, primerange(2, top + 2)))
powers = {}
for p in primes:
    h = p
    while h <= top:
        powers[h] = p
        h *= p

def shells(n):
    return sorted((h for h in powers if n < 2*h and h <= n-3), reverse=True)

def columns(r, p):
    b = [1]
    c = 1
    for i in range(1, r + 1):
        c = c * (r + 1 - i) // i
        b.append((c if i % 2 == 0 else -c) % p)
    return [tuple(b[j-s] if 0 <= j-s <= r else 0 for s in range(4))
            for j in range(r+4)]

def signature(mask, cols, offset, p):
    a = b = c = d = 0
    while mask:
        bit = mask & -mask
        x, y, z, t = cols[offset + bit.bit_length()-1]
        a += x; b += y; c += z; d += t
        mask ^= bit
    return (a % p, b % p, c % p, d % p)

def subset_rows(cols, p):
    out = np.empty((1 << len(cols), 4), dtype=np.int32)
    out[0] = 0
    u = 1
    for col in cols:
        out[u:2*u] = (out[:u] + np.array(col, dtype=np.int32)) % p
        u *= 2
    return out

deadline = monotonic() + 235
def join(n, h, w0, parents):
    p = powers[h]
    r = n-3-h
    w = r+4
    g = w-w0
    N = 1 << g
    if g > 20:
        return None, f"{g} new bits per side; table limit 2^20"
    cols = columns(r, p)
    groups = defaultdict(list)
    la, rb = {}, {}
    for L, R in parents:
        if L not in la:
            la[L] = signature(L, cols, 0, p)
        if R not in rb:
            rb[R] = signature(R, cols, g, p)
        delta = tuple((b-a) % p for a,b in zip(la[L],rb[R]))
        groups[delta].append((L,R))
    work = len(groups)*N
    if work > 45_000_000:
        return None, f"{len(groups)} distinct offsets x {N} extensions = {work} probes"
    left = subset_rows(cols[w0:], p)
    right = subset_rows(cols[:g], p)
    place = np.array([1,p,p*p,p**3], dtype=np.int64)
    lk = left @ place
    order = np.argsort(lk, kind='stable')
    lk = lk[order]
    keys = list(groups)
    block = max(1, 120_000 // N)
    out = []
    for start in range(0,len(keys),block):
        if monotonic() > deadline:
            return None, "time budget"
        batch = keys[start:start+block]
        delta = np.asarray(batch, dtype=np.int32)
        q = ((delta[:,None,:]+right[None,:,:]) % p) @ place
        q = q.ravel()
        low = np.searchsorted(lk,q)
        ix = np.flatnonzero(lk[np.minimum(low,N-1)] == q)
        hi = np.searchsorted(lk, q[ix], side='right')
        for k, stop in zip(ix.tolist(), hi.tolist()):
            j,b = divmod(k,N)
            ps = groups[batch[j]]
            if len(out) + (stop-int(low[k]))*len(ps) > 250_000:
                return None, "more than 250000 surviving assignments"
            for idx in range(int(low[k]),stop):
                a = int(order[idx])
                out.extend((L | (a << w0), (R << g) | b) for L,R in ps)
    return out, f"{len(groups)} offsets, {work} probes"

H = shells(n)
print("shells and moduli:", [(h,powers[h]) for h in H[:24]], flush=True)
w, parents = 1, [(0,0),(0,1)]  # F(0)=0; the right mask is in increasing physical order
for h in H:
    if monotonic() > deadline:
        print("STOP before",h,"time budget"); break
    new, desc = join(n,h,w,parents)
    if new is None:
        print("STOP before",h,desc,flush=True); break
    w = n-h+1
    parents = new
    assert (0,0) in parents
    print("DONE",h,"width per side",w,"survivors",len(parents),
          "unassigned center",n+1-2*w,desc,flush=True)
    if n+1-2*w <= 32:
        print("CENTER READY"); break

choices = []
for nn in range(n+1, top+1):
    if any(x in primes for x in range(nn-2,nn+2)):
        continue
    hs = shells(nn)
    gaps = [nn-hs[0]] + [x-y for x,y in zip(hs,hs[1:12])]
    choices.append((max(gaps[:6]),sum(1 << g for g in gaps[:8]),nn,hs[:8],gaps[:8]))
print("next eligible:", min(choices,key=lambda a:a[2]))
print("favorable early gaps:", sorted(choices)[:8])
```
