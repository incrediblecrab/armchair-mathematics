```python
import base64, json, zlib
from collections import defaultdict
from math import prod
import numpy as np

def lut(cols):
    a = np.zeros(1 << len(cols), dtype=np.uint16)
    for i, c in enumerate(cols):
        a[1 << i:2 << i] = a[:1 << i] ^ c
    return a

def geometry(r, minus):
    n = 2*r
    x = np.arange(1 << n, dtype=np.uint16)
    lo = ((1 << n)-1)//3
    dual = ((x & lo) << 1) | ((x >> 1) & lo)
    par = np.array([i.bit_count() & 1 for i in range(len(x))], dtype=np.uint16)
    q = par[x & (x >> 1) & lo]
    if minus:
        q = q ^ par[x >> (n-2)]
    return x, dual, par, q

def profile(g, x, dual, par, q):
    N = lut(g) ^ x
    w = x
    col = q.astype(np.uint32)
    height = np.zeros(len(x), dtype=np.uint32)
    length = np.zeros(len(x), dtype=np.uint32)
    for j in range(1, len(g)+1):
        length += (w != 0)
        w = N[w]
        height[w] = j
        col |= par[dual & w].astype(np.uint32) << j
        if not w.any():
            break
    assert not w.any()
    col = ((col*16 + height)*16 + length)
    a, b = np.unique(col, return_counts=True)
    key = (a.tobytes(), b.tobytes())
    return key, (N,col)

# A matching profile is only a proposed fusion. Certify it by constructing
# an invertible linear isometry intertwining the two matrices.
def isometric(source, target, x):
    N, color = source
    M, other = target
    S = np.array([0], dtype=np.uint16)
    domain_basis, levels = [], []
    while len(S) < len(x):
        inside = np.zeros(len(x), dtype=bool)
        inside[S] = True
        eligible = x[(~inside) & inside[N]]
        pairs = (color[eligible].astype(np.uint64) << 12) | N[eligible]
        keys, inv, counts = np.unique(pairs, return_inverse=True, return_counts=True)
        v = int(eligible[np.argmin(counts[inv])])
        j = int(np.flatnonzero(S == N[v])[0])
        idx = np.arange(len(S)) if len(S) <= 32 else np.array([0]+[1 << i for i in range(len(domain_basis))])
        levels.append((j, idx, color[S[idx] ^ v]))
        domain_basis.append(v)
        S = np.concatenate((S, S ^ v))
    def visit(i, T):
        if i == len(levels):
            assert np.array_equal(other[T], color[S])
            return True
        j, idx, want = levels[i]
        choices = x[(M == T[j]) & (other == want[0])]
        choices = choices[~np.isin(choices,T)]
        for t, c in zip(T[idx[1:]], want[1:]):
            choices = choices[other[choices ^ t] == c]
            if not len(choices):
                return False
        for w in choices:
            if visit(i+1, np.concatenate((T,T ^ w))):
                return True
        return False
    return visit(0, np.array([0],dtype=np.uint16))

def order(r,minus):
    return 2 * 2**(r*(r-1)) * (2**r - (-1)**minus) * prod(4**i-1 for i in range(1,r))

data = {}
for minus in (0,1):
    previous = [((1,2),1)]
    data[1,minus] = previous
    for r in range(2,7):
        x,dual,par,q = geometry(r,minus)
        y,dual0,par0,q0 = geometry(r-1,minus)
        singular = len(x)-int(q.sum())-1
        buckets = {}
        tested = 0
        for h, hsize in previous:
            N0 = lut(h)^y
            image = np.unique(N0)
            red = np.full(len(y),65535,dtype=np.uint16)
            for t in range(len(y)):
                if red[t] == 65535:
                    red[t^image] = t
            # Thin the translation cosets by an explicit subgroup of C(h).
            roots = y[(N0==0) & (q0==1) & (red!=0)]
            dualroots = dual0[roots]
            pending = set(map(int,np.unique(red)))
            while pending:
                t = min(pending)
                orbit = {t}
                queue = [t]
                for v in queue:
                    for w in np.unique(red[v ^ roots[par0[v & dualroots] != 0]]):
                        w = int(w)
                        if w not in orbit:
                            orbit.add(w)
                            queue.append(w)
                pending.difference_update(orbit)
                # P = V_0 : O(V_0), acting on a hyperbolic plane plus V_0.
                g = (1, 2^(t<<2)^int(q0[t])) + tuple(
                    (z<<2)^int(par0[z & dual0[t]]) for z in h)
                key, obj = profile(g,x,dual,par,q)
                if key not in buckets:
                    buckets[key] = [g,obj,0]
                else:
                    assert isometric(buckets[key][1],obj,x), (r,minus,g)
                    tested += 1
                buckets[key][2] += hsize * len(image) * len(orbit)
        previous = []
        for g,(N,col),countP in buckets.values():
            fixed = int(np.count_nonzero((N==0) & (q==0)))-1
            size,rem = divmod(singular*countP,fixed)
            assert rem == 0 and order(r,minus)%size == 0
            previous.append((g,size))
        assert sum(size for g,size in previous) == 2**(2*r*(r-1))
        data[r,minus] = previous
        print("rank, minus, even unipotent classes, certified fusions:",
              r,minus,len(previous),tested,flush=True)
payload = [[r,s,rows] for (r,s),rows in sorted(data.items())]
print("UNIPOTENT_DATA",base64.b85encode(zlib.compress(json.dumps(payload,separators=(',',':')).encode(),9)).decode())
```
