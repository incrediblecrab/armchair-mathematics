```python
from itertools import product
from math import comb, prod
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def tail(m, r):
    return sum(comb(m, i) for i in range(r + 1))

def allocations(k, d):
    if d == 1:
        yield (k,)
    else:
        for i in range(k + 1):
            for rest in allocations(k - i, d - 1):
                yield (i,) + rest

def test(n, p, q, r0, r1):
    h, rem = divmod(n - p - q - 1, 2)
    assert rem == 0 and 0 <= min(r0, r1) <= max(r0, r1) <= h
    m = [p + 2*r0, p - 1 + 2*r1]
    # The specified prefix and suffix sum to n-2, leaving one free
    # nonselector coordinate, immediately after each slice's prefix.
    cuts = np.array(sorted({0, n-1, m[0], m[0]+1, m[1], m[1]+1}))
    d = np.diff(cuts)
    shape = tuple(map(int, d + 1))
    x = np.indices(shape, dtype=np.int16).reshape(len(d), -1).T
    N = len(x)
    stride = np.array([prod(shape[i+1:]) for i in range(len(d))])
    ids, weights = [], []
    for e, r in enumerate((r0, r1)):
        pre, suf = cuts[1:] <= m[e], cuts[:-1] > m[e]
        s = q - 1 + e + 2*(h-r)
        assert sum(d[suf]) == s
        ok = ((d[pre]-x[:, pre]).sum(1) <= r) & (x[:, suf].sum(1) <= h-r)
        ids.append(np.flatnonzero(ok))
        w = [prod(comb(int(a), int(b)) for a,b in zip(d,u)) for u in x[ok]]
        assert sum(w) == 2*tail(m[e], r)*tail(s, h-r)
        weights.append(w)

    l, k = map(len, ids)
    L = np.arange(1, l+1)
    g = l+1
    down = lambda i: g + N-1-i
    up = lambda i: g + N+i
    R = np.arange(g+2*N, g+2*N+k)
    t = int(R[-1]+1)
    rows, cols = [], []
    def arcs(a,b):
        a,b = np.broadcast_arrays(a,b)
        rows.append(a.ravel().astype(np.int32))
        cols.append(b.ravel().astype(np.int32))

    arcs(0,L)
    arcs(R,t)
    arcs(down(ids[1]),R)
    arcs(up(ids[1]),R)
    for j in range(len(d)):
        i = np.flatnonzero(x[:,j] < d[j])
        arcs(down(i+stride[j]),down(i))
        arcs(up(i),up(i+stride[j]))

    # I<p iff the right type is below d-u plus at most p-1 units;
    # O<q iff it is above d-u minus at most q-1 units.
    center = d-x[ids[0]]
    for a in allocations(p-1,len(d)):
        arcs(L,down(np.minimum(d,center+a) @ stride))
    for a in allocations(q-1,len(d)):
        arcs(L,up(np.maximum(0,center-a) @ stride))

    a,b = np.concatenate(rows),np.concatenate(cols)
    assert (a < b).all()
    G = coo_matrix((np.ones(2*len(a),dtype=np.int32),
                    (np.r_[a,b],np.r_[b,a])),shape=(t+1,t+1)).tocsr()
    G.sort_indices()
    ptr, idx = G.indptr, G.indices
    row = np.repeat(np.arange(t+1,dtype=np.int32), np.diff(ptr))
    W = list(map(sum,weights))
    inf = 2*min(W)+1
    dtype = np.int64 if max(inf,max(map(max,weights))).bit_length() <= 62 else object
    cap = np.zeros(len(idx),dtype=dtype)
    cap[row < idx] = inf
    assert np.array_equal(idx[:l],L) and (idx[ptr[R+1]-1] == t).all()
    cap[:l], cap[ptr[R+1]-1] = weights[0], weights[1]

    # Capacity scaling keeps each SciPy integer augmentation below 2^28.
    # A previous minimum cut can use only terminal arcs, so adding b
    # precision bits can increase its capacity by at most (l+k)*(2^b-1)
    # beyond the scaled previous flow.
    clip = 1 << 28
    bits = min(15,(clip//(l+k+1)).bit_length()-1)
    assert bits >= 1
    high = max(map(max,weights)).bit_length()-1
    f = np.zeros_like(cap)
    value = 0
    for shift in range(high//bits*bits,-1,-bits):
        f *= 1 << bits
        residual = (cap >> shift)-f
        assert residual.min() >= 0
        C = csr_matrix((np.minimum(residual,clip).astype(np.int32),idx,ptr),
                       shape=G.shape)
        ans = maximum_flow(C,0,t,method="dinic")
        df = ans.flow.tocsr()
        df.sort_indices()
        assert np.array_equal(df.indptr,ptr) and np.array_equal(df.indices,idx)
        f += df.data
        assert 0 <= int(ans.flow_value) <= clip
        value = (value << bits)+int(ans.flow_value)

    H = csr_matrix(((cap>f).astype(np.int8),idx,ptr),shape=G.shape)
    H.eliminate_zeros()
    src = np.zeros(t+1,dtype=bool)
    src[breadth_first_order(H,0,directed=True,return_predecessors=False)] = True
    assert not src[t]
    keep = (src[L],~src[R])
    chosen = [sum(w for w,b in zip(ws,mask) if b) for ws,mask in zip(weights,keep)]
    assert sum(W)-sum(chosen) == value
    y = x[ids[1][keep[1]]]
    imin, omin = n,n
    for u in x[ids[0][keep[0]]]:
        z = u+y-d
        if len(z):
            imin = min(imin,int(np.maximum(z,0).sum(axis=1).min()))
            omin = min(omin,int(np.maximum(-z,0).sum(axis=1).min()))
    assert imin >= p and omin >= q
    baseline = [2*tail(p+2*r,r)*tail(q+2*(h-r),h-r) for r in range(h+1)]
    B = max(baseline)
    print(dict(params=(n,p,q,r0,r1), cells=d.tolist(), types=(l,k),
               admitted=W, mincut=value, retained=chosen, optimum=sum(chosen),
               product=B, product_r=[r for r,z in enumerate(baseline) if z==B],
               gap=sum(chosen)-B, cross_minima=(imin,omin)),flush=True)
    if sum(chosen)>B:
        for e,mask in enumerate(keep):
            print("retained lexicographic admitted-type bitmask, slice",e,
                  hex(sum(1<<int(i) for i in np.flatnonzero(mask))),flush=True)
        return True
    return False

for pair in [(16,12),(15,13),(14,14),(14,15),(13,15),(12,16)]:
    if test(65,4,4,*pair):
        break
```
