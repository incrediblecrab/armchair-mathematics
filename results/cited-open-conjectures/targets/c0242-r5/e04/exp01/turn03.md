```python
from math import comb
from time import monotonic
import numpy as np
from sympy import primerange

n = 8199
strips = sorted((n-p, p) for p in map(int, primerange(4100, n+1)))
start = monotonic()

def digits(ids, width):
    out = np.empty((len(ids), width), np.int8)
    for j in range(width):
        out[:,j] = ids % 3 - 1
        ids = ids // 3
    return out

def sums(C, p):
    x = np.zeros(1, np.int32)
    y = x.copy()
    for b,c in C:
        x = np.concatenate((x-b, x, x+b))
        y = np.concatenate((y-c, y, y+c))
    return x % p, y % p

def step(chunks, C, p, b):
    w = chunks[0].shape[1]
    d = len(C)-w
    nr = sum(map(len,chunks))
    _,h = min((nr*3**i + 3**(d-i), i) for i in range(d+1)
              if 3**(d-i) <= 4800000)
    if nr*3**h > 90000000 or 3**h > 4800000:
        return None, ("work limit",nr*3**h,3**(d-h))
    rx,ry = sums(C[w+h:],p)
    have = rx + p*ry
    del rx,ry
    order = np.argsort(have,kind="stable").astype(np.int32)
    keys = have[order]
    present = np.zeros(p*p, bool)
    present[have] = True
    bits = np.packbits(present, bitorder="little")
    del present, have
    lx,ly = sums(C[w:w+h],p)
    out = []
    counts = np.zeros(b,np.int64)
    while chunks:
        block = chunks.pop()
        for off in range(0,len(block),150000):
            P = block[off:off+150000]
            s = (P @ C[:w]) % p
            stride = max(1,150000//len(P))
            for j in range(0,len(lx),stride):
                x = (-s[:,0] - lx[j:j+stride,None]) % p
                y = (-s[:,1] - ly[j:j+stride,None]) % p
                need = (x+p*y).ravel()
                ix = np.flatnonzero((bits[need>>3] >> (need&7)) & 1)
                if not len(ix):
                    continue
                q = need[ix]
                lo = np.searchsorted(keys,q,"left")
                mult = np.searchsorted(keys,q,"right") - lo
                assert mult.min() >= 1
                nm = int(mult.sum())
                if (int(counts.sum())+nm)*len(C) > 135000000:
                    return None, ("output limit",int(counts.sum())+nm)
                ri = order[np.repeat(lo-(np.cumsum(mult)-mult),mult)+np.arange(nm)]
                ix = np.repeat(ix,mult)
                old = P[ix%len(P)]
                counts += np.bincount(np.argmax(old[:,:b]!=0,axis=1),minlength=b)
                out.append(np.column_stack((old,digits(j+ix//len(P),h),digits(ri,d-h))))
    return out, tuple(map(int,counts))

def solve(t,b):
    # Simultaneously cover t,...,t+b-1, with the first nonzero trit +1.
    P = digits(np.arange(3**b),b)
    j = np.argmax(P!=0,axis=1)
    P = P[P[np.arange(len(P)),j]==1]
    chunks = [P]
    trace = []
    for e,p in strips:
        if e<t:
            continue
        assert e >= t+b-1
        C = []
        for k in range(t,e+1):
            v = (-1)**k * comb(e,e-k) % p
            C.append((v,v*(e-2*k)**2 % p))
        chunks,counts = step(chunks,np.array(C,np.int32),p,b)
        trace.append((e,p,counts))
        if not chunks or monotonic()-start > 245:
            break
    return trace

cases = [(207,3),(411,3),(917,3),(1253,3),(1679,3),(2219,1),(2421,3),(3053,1)]
finished = []
for t,b in cases:
    if monotonic()-start > 245:
        break
    trace = solve(t,b)
    print("first indices",list(range(t,t+b)),"(endpoint,prime,counts by first index):",trace,flush=True)
    for j in range(b):
        if any(isinstance(c[0],int) and c[j]==0 for _,_,c in trace):
            finished.append(t+j)
all_open = [207,208,209,411,412,413,789,917,918,919,1253,1254,1255,
            1679,1680,1681,2219,2421,2422,2423,2577,2578,2579,2580,2581,3053]
print("excluded:",sorted(finished))
print("still open:",sorted(set(all_open)-set(finished)))
print("elapsed:",round(monotonic()-start,2))
```
