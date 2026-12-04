```python
from hashlib import sha256
import numpy as np

# Independent generator and forward certificate. No earlier files are needed.
# Each scoring call uses a complete root-to-terminal word, not role-tagged windows.
bands = [(j, j) for j in range(1, 11)] + [(11, 16)] + [
    (2**j + 1, 2**(j+1)) for j in range(4, 10)
] + [(1025, 10000)]
upper = np.zeros(1026, dtype=np.int32)
for lo, hi in bands:
    upper[lo] = hi

HINF, S, BAD = 3073, 6000, -100_000_000
gain = np.zeros((1026, HINF+1), dtype=np.int32)
for d, _ in bands:
    for h in range(d+1, HINF):
        l, u = -1, 1000
        while u-l > 1:
            m = (u+l)//2
            a = 1000*(h+d)-m*h
            if a <= 0 or a*a <= 4_000_000*d*h:
                u = m
            else:
                l = m
        gain[d,h] = u
    gain[d,HINF] = 1000

def layer(w, j, D):
    r = len(w)-1
    def slots(i):
        if not 0 <= i <= r:
            return 0, 0, 0
        if i == 0:
            return 0, 0, upper[w[1]]
        prev = upper[w[i-1]] - ((1 < i < r) & (w[i] == 2))
        same = np.where((2 <= i <= r-2) & (w[i] == 2), 0, upper[w[i]]-1)
        nxt = upper[w[i+1]]-int(i+1 < r) if i < r else 0
        return prev, same, nxt

    def cap(i):
        # Finite widths give caps <=3071; an unbounded slot stays unbounded
        # after subtracting one or two. Only its first three slots are queried.
        return np.minimum(D, np.minimum(HINF, sum(slots(i))))

    if not j:
        return 6*gain[w[1], cap(1)]
    slots0 = slots(j)
    caps = tuple(cap(i) for i in (j-1,j,j+1))
    p, m, f = slots0
    eligible = np.maximum(np.where(p > 0, caps[0], 0),
               np.maximum(np.where(m > 0, caps[1], 0), np.where(f > 0, caps[2], 0)))
    unrestricted = np.where(caps[1] >= 4, 6*gain[4,eligible], -S)
    result = []
    for child in (0, 1):
        bound = unrestricted
        for d in range(1+child, 4):
            # Reserve one parent and, for a sender, one child. Fill remaining
            # slots greedily by gain. This differs from enumerating degree triples.
            gp, gm, gf = (gain[d,h] for h in caps)
            charge = gp + child*gf
            avail = [p-1, m, f-child]
            ok = (p >= 1) & (f >= child) & (caps[1] >= d)
            left = d-1-child
            for z in range(left):
                a, b, c = [np.where(n > 0, g, -1) for n,g in zip(avail,(gp,gm,gf))]
                top = np.maximum(a,np.maximum(b,c))
                ok = ok & (top >= 0)
                charge = charge + top
                if z+1 < left:
                    first = (a == top)
                    second = ~first & (b == top)
                    avail = [avail[0]-first, avail[1]-second, avail[2]-(~first & ~second)]
            bound = np.maximum(bound, np.where(ok, (6//d)*charge, -S))
        result.append(bound)
    free, sender = result
    base = 1 if j == r else 2
    ns = 2 if j+1 < r else int(j < r)
    return np.where(w[j] == 1025, S*(base-23),
                    S*base + w[j]*(free-S) + ns*(sender-free))

def run(K):
    sat = K == 3
    I = np.array([a for a,_ in bands if a >= 2 and (sat or a <= K+2)],dtype='i4')
    T = np.array([a for a,_ in bands if sat or a <= K+1],dtype='i4')
    D = HINF if sat else K+2
    def table(axes, tail, centers):
        w = (1, *np.ix_(*axes), *tail)
        val = sum(layer(w,j,D) for j in centers)
        return np.broadcast_to(val,tuple(map(len,axes))).astype('i4',copy=True)

    # Interior score at depth 3 of radius 6, suffix at depths 3..5
    # of radius 5, prefix at depths 0..2 of radius 5.
    W = table([I]*5,(1,),[3])
    E = table([I]*4+[T],(),[3,4,5])
    P = table([I]*4,(1,),[0,1,2])
    maxima = []
    for r in range(1,5):
        axes = [I]*(r-1)+[T]
        A = table(axes,(),range(r+1))
        k = 1+sum(np.ix_(*axes))-2*r
        maxima.append(int(A[k >= K if sat else k == K].max()))

    # Independent direction: propagate maximum reachable PREFIX scores.
    # A saturated history stores min(3, consumed interior excess).
    spent = sum(np.ix_(I,I,I,I))-8
    bins = np.minimum(K,spent) if sat else spent
    F = np.stack([np.where(bins == b,P,BAD) for b in range(K+1)])
    seed = F.copy()
    sweeps = 0
    while True:
        after = F.copy()
        for b in range(K+1):
            for e, value in enumerate(I.tolist()):
                nb = b+value-2
                if not sat and nb > K:
                    continue
                nb = min(nb,K)
                v = np.where(F[b] != BAD, F[b]+W[...,e], BAD).max(axis=0)
                np.maximum(after[nb,:,:,:,e], v, out=after[nb,:,:,:,e])
        if np.array_equal(after,F):
            break
        F = after
        sweeps += 1
        assert sweeps < 100

    # Check every legal initial history, continuation from a reachable
    # history, and terminal extension using fresh budget conditions.
    assert np.all(F >= seed)
    roots = int(np.count_nonzero(seed != BAD))
    cont = ends = 0
    longmax = BAD
    for b in range(K+1):
        reachable = F[b] != BAD
        count = int(reachable.sum())
        for e,w in enumerate(I.tolist()):
            budget = b+(w-2)
            if budget > K and not sat:
                continue
            rhs = F[min(K,budget),:,:,:,e][None,...]
            assert np.all(~reachable | (F[b]+W[...,e] <= rhs))
            cont += count
        for t,w in enumerate(T.tolist()):
            budget = b+(w-1)
            if (budget >= 3 if sat else budget == K):
                vals = (F[b]+E[...,t])[reachable]
                if vals.size:
                    longmax = max(longmax,int(vals.max()))
                ends += count
    maxima.append(longmax)

    # Cross-check the independently regenerated score generator against the
    # PREVIOUS reverse-potential fingerprints, not against files on disk.
    U0 = np.stack([E[..., (b+T-1 >= K) if sat else (b+T-1 == K)].max(axis=-1)
                   for b in range(K+1)])
    U = U0.copy()
    for _ in range(100):
        N = U0.copy()
        for b in range(K+1):
            for e,w in enumerate(I.tolist()):
                nb = b+w-2
                if sat or nb <= K:
                    np.maximum(N[b], W[...,e]+U[min(nb,K),:,:,:,e][None,...],out=N[b])
        if np.array_equal(U,N):
            break
        U = N
    else:
        raise AssertionError("reverse sweep did not terminate")
    expected = [
        "e8b375a7aea983d03e8c9540d57ad115d2b8b8105ce731a9e185f4752a157377",
        "964a202d1237ae7956da59e2c3d80c06892a8256af5604ccc07e160343d60a00",
        "60f81783068dff1c2a2dda3ba579a3d33a5503dfce0d291e8bf17afc1e9fd43b",
    ]
    digest = sha256(U.astype('<i4').tobytes()).hexdigest()
    assert digest == expected[K-1], (K,digest)
    # A forward prefix and a backward suffix from the same state can be
    # concatenated. Check their sum for every reachable budget/history.
    assert int((F+U)[F != BAD].max()) == longmax
    print("K", K, "forward maxima", maxima, "forward sweeps", sweeps,
          "reachable root/continuation/ending checks", (roots,cont,ends),
          "reverse potential hash independently matched", digest, flush=True)

for K in (1,2,3):
    run(K)
```
