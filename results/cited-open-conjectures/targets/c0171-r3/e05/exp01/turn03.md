```python
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
from tempfile import mkdtemp

import numpy as np

# Self-contained: generate, export, reopen, and check in this same run.
out = Path(mkdtemp(prefix="randic-cert-", dir="."))
S, U, INF, BIG = 1000, 6000, 3073, 10000
Z, ROOT = ("Z", 0, 0), ("R", 1, 1)
inner = frozenset(("F", "M", "P", "FP"))
bands = [(x, x) for x in range(2, 11)] + [
    (11, 16), (17, 32), (33, 64), (65, 128), (129, 256),
    (257, 512), (513, 1024), (1025, BIG)]
assert len(bands) == 17 and 3*1024-1 < INF < BIG-2

# For B={i:w_i>=1025}, x_i=sqrt(w_i), y_i=max_{|j-i|<=2}sqrt(w_j).
# A maximizer for i in B belongs to B and serves at most five i. Therefore
# sum_B(y_i-32)<=5 sum_B(x_i-32). With t=mean_B(x_i), Cauchy yields
# mean_B(x_i^2/y_i)>=t^2/(5t-128)>=512/25, by (5t-256)^2>=0.
# Each individual vertex saves >=(2/sqrt(3)-1/96)/y_i, since its
# neighbor degrees are <=3y_i^2 and y_i>=32. Only the SUM of the layer
# savings is replaced by 23|B|; no individual layer need save 23.
assert 3*15**2 < 4*13**2
assert (15*96-13)*512 > 23*13*96*25

@lru_cache(None)
def gains(d):
    row = np.zeros(INF+1, np.int64)
    for h in range(d+1, INF):
        v = S - (isqrt(4*S*S*d*h)-S*d)//h
        # Independently certify v-1 < S(1-sqrt(d/h))^2 <= v.
        a = S*(h+d)-v*h
        assert (a <= 0 or a*a <= 4*S*S*d*h)
        assert a+h > 0 and (a+h)**2 > 4*S*S*d*h
        row[h] = v
    row[INF] = S
    assert np.all(row[1:] >= row[:-1])
    return row

def axes(tags, alph):
    result = []
    for i, (tag, choices) in enumerate(zip(tags, alph, strict=True)):
        sh = [1]*len(tags)
        sh[i] = -1
        lo, hi = np.array(choices, dtype=np.int64).T
        result.append((tag, lo.reshape(sh), hi.reshape(sh)))
    return result

def caps(a, b, c):
    if b[0] == "Z":
        return (0, 0, 0)
    if b[0] == "R":
        return (0, 0, c[2])
    p, m, n = a[2], b[2]-1, c[2]
    if b[0] in inner and a[0] != "R":
        p = p - (b[2] == 2)   # Two vertices need disjoint nonempty parent sets.
    if b[0] == "M":
        m = np.where(b[2] == 2, 0, m)  # Only for 2 <= i <= r-2.
    if c[0] in inner:
        n = n-1                # No nonroot vertex can cover an interior successor.
    return p, m, n

def degree(a, b, c, delta):
    return np.minimum(delta, sum(caps(a, b, c)))

def layer(a, b, c, d, e, delta):
    hd = degree(c, d, e, delta)
    if c[0] == "R":
        # Root actual degree = actual next width. Smaller d and larger h
        # increase the upper bound on the total charge.
        low, h = np.broadcast_arrays(d[1], hd)
        ans = np.zeros(low.shape, np.int64)
        for q in np.unique(low):
            np.copyto(ans, 6*gains(int(q))[h], where=(low == q))
        return ans
    hb, hc = degree(a, b, c, delta), degree(b, c, d, delta)
    p, m, n = caps(b, c, d)
    assert np.all(p >= 1) and np.all(m >= 0) and np.all(n >= 0)
    H = np.maximum(hb, np.maximum(np.where(m > 0, hc, 0), np.where(n > 0, hd, 0)))
    # For q>=4 the total charged at one vertex is at most G(4,H)/S.
    ordinary = np.where(hc >= 4, 6*gains(4)[H], 0)
    sender = ordinary.copy()
    for q in (1, 2, 3):
        gp, gm, gn = (gains(q)[h] for h in (hb, hc, hd))
        # Exhaustively allocate q neighbors. Every nonroot needs >=1
        # parent, including a leaf. Senders additionally need >=1 child.
        for parents in range(1, q+1):
            for children in range(q-parents+1):
                peers = q-parents-children
                legal = (hc >= q) & (p >= parents) & (m >= peers) & (n >= children)
                val = np.where(legal, (6//q)*(parents*gp + peers*gm + children*gn), 0)
                ordinary = np.maximum(ordinary, val)
                if children:
                    sender = np.maximum(sender, val)
    assert np.all(sender <= ordinary) and np.all(ordinary <= U)
    s = 2 if d[0] in inner else int(d[0] == "T")
    base = 1 if c[0] == "T" else 2
    # Charge minus excess decreases with width for fixed per-vertex bounds.
    ans = base*U + (c[1]-s)*(ordinary-U) + s*(sender-U)
    return np.where(c[1] == 1025, (base-23)*U, ans)

def subtotal(layers, positions, delta):
    padded = [Z, Z] + layers + [Z, Z]
    return sum(layer(*padded[i:i+5], delta) for i in positions)

def direct_tags(r):
    tags = []
    for i in range(1, r):
        first, penultimate = i == 1, i == r-1
        tags.append("FP" if first and penultimate else
                    "F" if first else "P" if penultimate else "M")
    return tags+["T"]

assert [direct_tags(r) for r in range(1, 6)] == [
    ["T"], ["FP","T"], ["F","P","T"], ["F","M","P","T"], ["F","M","M","P","T"]]

def materialize(x, shape):
    a = np.broadcast_to(x, shape)
    assert a.min() > -(2**30) and a.max() < 2**30
    return a.astype(np.int32)

def generate(K):
    opened = K == 3
    I = bands if opened else [(i,i) for i in range(2, K+3)]
    T = [(1,1)] + (I if opened else [(i,i) for i in range(2, K+2)])
    delta = INF if opened else K+2
    N, shape = len(I), (len(I),)*4
    W = np.empty(shape+(N,), np.int32)
    E = np.empty(shape+(len(T),), np.int32)
    mid, last = axes("MMMM",[I]*4), axes("MMMP",[I]*4)
    for j, (lo, hi) in enumerate(I):
        W[...,j] = materialize(layer(*mid, ("M",lo,hi), delta), shape)
    for j, (lo, hi) in enumerate(T):
        E[...,j] = materialize(subtotal(last+[("T",lo,hi)], range(2,5), delta), shape)
    prefix = materialize(subtotal([ROOT]+axes("FMMM",[I]*4), range(3), delta), shape)
    tables = dict(interior=np.array(I), terminal=np.array(T), transition=W,
                  ending=E, prefix=prefix, unit=np.int64(U))
    for r in range(1,5):
        alph = [I]*(r-1)+[T]
        tables[f"short{r}"] = materialize(
            subtotal([ROOT]+axes(direct_tags(r),alph), range(r+1), delta),
            tuple(map(len,alph)))

    tc = np.array([a-1 for a,_ in T])
    end = np.stack([E[..., (tc >= b) if opened else (tc == b)].max(axis=-1)
                    for b in range(K+1)]).astype(np.int64)
    pot = end.copy()
    for it in range(1, 50):
        nex = end.copy()
        for b in range(K+1):
            for j,(w,_) in enumerate(I):
                rem = b-(w-2)
                if rem >= 0 or opened:
                    nex[b] = np.maximum(nex[b], W[...,j]+pot[max(0,rem),:,:,:,j])
        if np.array_equal(nex,pot):
            break
        pot = nex
    tables["potential"] = pot
    file = out/f"k{K}.npz"
    np.savez_compressed(file, **tables)
    print("export", file.name, "bytes", file.stat().st_size, "iterations", it,
          "potential_sha256", sha256(pot.astype("<i8").tobytes()).hexdigest(), flush=True)
    return file

def verify(file, K):
    # No Bellman iterations here. Check individual inequalities on the
    # serialized tables using an explicit oldest-axis slice for every shift.
    with np.load(file, allow_pickle=False) as f:
        I, T = f["interior"][:,0], f["terminal"][:,0]
        W,E,P,V = (f[n].astype(np.int64) for n in ("transition","ending","prefix","potential"))
        assert int(f["unit"]) == U
        target = {1:-1044, 2:-1614, 3:-534}[K]
        counts = dict(ending=0, transition=0, root=0)
        worst = {}
        maxima = []
        def check(kind, arr, ctx):
            a = np.asarray(arr)
            if not a.size:
                return
            counts[kind] += a.size
            ix = np.unravel_index(int(a.argmin()), a.shape)
            val = int(a[ix])
            if kind not in worst or val < worst[kind][0]:
                worst[kind] = (val, ctx, tuple(map(int, ix)))
        for b in range(K+1):
            for j,w in enumerate(T):
                excess = int(w)-1
                if excess == b or (K == 3 and excess > b):
                    check("ending", V[b]-E[...,j], (b,int(w)))
            for j,w in enumerate(I):
                rem = b+2-int(w)
                if rem < 0 and K != 3:
                    continue
                q = max(0, rem)
                for oldest in range(len(I)):
                    check("transition", V[b,oldest]-W[oldest,...,j]-V[q,:,:,:,j],
                          (b,int(I[oldest]),int(w)))
        def root_check(label, scores, legal, alphabet):
            legal = np.broadcast_to(legal, scores.shape)
            if not np.any(legal):
                return
            # Explicit int64 sentinel, including for the short int32 tables.
            a = np.where(legal, scores.astype(np.int64), np.int64(-10**14))
            ix = np.unravel_index(int(a.argmax()), a.shape)
            widths = tuple(int(choices[j]) for choices,j in zip(alphabet,ix,strict=True))
            val = int(a[ix])
            maxima.append((label,val,widths))
            check("root", target-a[legal], (label,widths))
        for r in range(1,5):
            A = f[f"short{r}"]
            indexes = np.indices(A.shape, sparse=True)
            alph = [I]*(r-1)+[T]
            k = 1-2*r+sum(choices[ix] for choices,ix in zip(alph,indexes,strict=True))
            root_check(r, A, k >= K if K == 3 else k == K, alph)
        used = sum(I[ix]-2 for ix in np.indices(P.shape,sparse=True))
        scores = P + np.take_along_axis(V, np.maximum(0,K-used)[None,...], axis=0)[0]
        root_check("5+", scores, True if K == 3 else used <= K, [I]*4)
        print("K", K, "root maxima (in 1/6000; widths are band lows)", maxima,
              "\ncounts",counts,"minimum slacks", {s:v[0] for s,v in worst.items()},
              "offending states",{s:v for s,v in worst.items() if v[0]<0},flush=True)
        for key in ("transition","ending","prefix","short1","short2","short3","short4"):
            print(key,sha256(f[key].astype("<i4").tobytes()).hexdigest()[:20],end="; ")
        print(flush=True)

print("export directory",out.resolve(),flush=True)
for K in (1,2,3):
    verify(generate(K),K)
```
