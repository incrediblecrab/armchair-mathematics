```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

def grid(q, r):
    return np.array(list(product(range(q), repeat=r)), dtype=np.int16)

def shears(r):
    pairs = list(combinations(range(r), 2))
    digits = grid(3, len(pairs))
    H = np.zeros((len(digits), r, r), dtype=np.int16)
    for k, (i, j) in enumerate(pairs):
        H[:, j, i] = digits[:, k]
    return H

def enc(x):
    return (x % 3) @ (3 ** np.arange(x.shape[-1]-1, -1, -1, dtype=np.int32))

# Certify rank-five witnesses in a form that works for an arbitrarily
# late first nonzero shear digit. Rows of H give F=-I+3^d H.
def rank5():
    X, H = grid(3, 5), shears(5)
    ytab = np.full((len(X), 5), -1, dtype=np.int16)
    ztab = ytab.copy()
    for i, v in enumerate(X):
        Z = (X + v) % 3
        js = np.flatnonzero((X + Z).sum(1) == 11)
        if len(js):
            ytab[i], ztab[i] = X[js[0]], Z[js[0]]
    ids = np.arange(len(H))
    count = 0
    for x in X[X.sum(1) == 6]:
        v = enc(-(x @ H[ids]))
        good = ytab[v, 0] >= 0
        hs = H[ids[good]]
        b = x + 3*ytab[v[good]]
        c = x + 3*ztab[v[good]]
        # When q=9M, M divisible by 3, use b'=Mb+d, c'=Mc+d.
        # The balanced correction makes b' mod 3 = x without changing length.
        d = x.copy()
        d[np.flatnonzero(x)[:2]] -= 3
        assert d.sum() == 0 and np.all(d[x == 0] == 0) and np.all(abs(d) <= 2)
        assert np.all((b+c).sum(1) == 45)
        assert np.all((c-b + 3*(x @ hs)) % 9 == 0)
        for M in (1, 3, 27):
            bp, cp = M*b, M*c
            if M > 1:
                bp, cp = bp+d, cp+d
            assert np.all((0 <= bp) & (bp < 9*M) & (0 <= cp) & (cp < 9*M))
            assert np.all((bp+cp).sum(1) == 45*M)
            bh = np.einsum("ni,nij->nj", bp.astype(np.int64), hs)
            assert np.all((cp-bp+3*M*bh) % (9*M) == 0)
        count += len(hs)
        ids = ids[~good]
    assert len(ids) == 1 and not H[ids[0]].any()
    # For F=-I exactly, use one E-closer (1,...,1).
    for q in (3, 9, 27, 81, 243):
        b = np.array([0,q-1,q-1,2,2])
        c = np.array([q-1,q-2,q-2,1,1])
        assert np.all((c-b+1) % q == 0) and (b+c).sum()+1 == 5*q
        assert np.all((0 <= b) & (b < q) & (0 <= c) & (c < q))
    print("r5 nonzero first shear digits with scalable certificates:", count,
          "; unsheared witness b=(0,q-1,q-1,2,2), c=(q-1,q-2,q-2,1,1), plus E-closer",
          flush=True)

X = grid(3, 4)
X9 = grid(9, 4)
H = shears(4)
U = np.ones(4, dtype=np.int16)
V = np.array([1,1,1,2], dtype=np.int16)
ALL = (1 << len(H)) - 1
add = enc(X[:,None,:] + X[None,:,:])
minus_xH = enc(-np.einsum("xi,hij->xhj", X, H))

def high_table(F):
    C = (X[:,None,:] - (X @ F)[None,:,:]) % 3
    sums = C.sum(2) + X.sum(1)
    T = np.zeros((2,81,17), dtype=bool)
    rows = np.arange(81)[:,None]
    T[0,rows,sums] = True
    T[1,rows,sums[:,X[:,-1] < 2]] = True
    return T

def lift_failures(ids, F, q, low, lookup, a=0, b=0, t=0):
    # At exponent 3q test F'=F+qH. Low counts are x,c; high counts
    # y,z are tabulated. Option b uses *both* split terms so their
    # contribution is V F', independent of the split vector.
    Y = low + b*V
    t0 = Y @ F + a*U
    c = -t0 % q
    need = 12*q - a - 2*b - 2*t - (low+c).sum(1)
    ok = (need % q == 0) & (need >= 0) & (need <= 16*q)
    for p,s,u,v in zip(low[ok,-1] == q-1, need[ok]//q,
                       enc(Y[ok]), enc(-((t0+c)[ok]//q))):
        ids &= ~lookup(int(p), int(s), int(u), int(v))
        if not ids:
            break
    return ids

def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

shifts = np.column_stack((grid(9,3), np.zeros(729, dtype=np.int16)))
core_hist = Counter()
q9_needs_single_tail = q9_full_bad = 0
first9 = None

def check_splits9(F):
    global q9_needs_single_tail, q9_full_bad, first9
    # One bit per reachable length. The entire body has length 63.
    D = (np.uint64(1) << X9.sum(1).astype(np.uint64)).reshape((9,)*4)
    for i, f in enumerate(F):
        for d in ((1,2,4) if i == 3 else (1,2,4,1)):
            D |= np.roll(D, tuple(d*f), axis=(0,1,2,3)) << np.uint64(d)
    def hit(h, l):
        return ((D[tuple((-h % 9).T)] >> np.uint64(l)) & np.uint64(1)).astype(bool)
    assert not hit(np.zeros((1,4), dtype=int),36)[0]
    best = np.full(len(shifts), 4, dtype=np.int8)
    both = np.zeros(len(shifts), dtype=bool)
    flags = list(product(range(2),repeat=3))
    hs = []
    for a,b,c in flags:
        h = a*U + b*(F.sum(0)-shifts) + c*(F[-1]+shifts)
        hs.append(h)
        ell = a+b+c
        yes = hit(h,36-ell)
        best[yes] = np.minimum(best[yes],ell)
        both |= hit(h,34-ell)
    core_hist.update(dict(zip(*[x.tolist() for x in np.unique(best,return_counts=True)])))
    for i in np.flatnonzero((best == 4) & ~both):
        q9_needs_single_tail += 1
        yes = np.zeros(len(X9),dtype=bool)
        for h,flags_i in zip(hs,flags):
            l = 35-sum(flags_i)
            yes |= hit(h[i]+X9,l) | hit(h[i]-X9,l)
            if yes.all():
                break
        q9_full_bad += int((~yes).sum())
        if not yes.all() and first9 is None:
            first9 = (F.tolist(),shifts[i].tolist(),X9[np.flatnonzero(~yes)[0]].tolist())

def rank4():
    n9 = n27 = 0
    fixed27 = Counter()
    first27 = None
    opts = [(1,0,0),(0,1,0),(1,1,0),(0,0,1),(1,0,1),(0,1,1),(1,1,1)]
    for diag in product((1,-1),repeat=4):
        for F3 in H + np.diag(diag):
            T = high_table(F3)
            if T[0,0,12]:
                continue
            @lru_cache(None)
            def lookup(p,s,u,v):
                hits = T[p,add[v,minus_xH[u]],s]
                return int.from_bytes(np.packbits(hits,bitorder="little").tobytes(),"little")
            m9 = lift_failures(ALL,F3,3,X,lookup)
            n9 += m9.bit_count()
            for j in members(m9):
                F9 = F3 + 3*H[j]
                check_splits9(F9)
                m = lift_failures(ALL,F9,9,X9,lookup)
                n27 += m.bit_count()
                for opt in opts:
                    if not m:
                        break
                    new = lift_failures(m,F9,9,X9,lookup,*opt)
                    fixed27[opt] += m.bit_count()-new.bit_count()
                    m = new
                fixed27["unresolved"] += m.bit_count()
                if m and first27 is None:
                    first27 = (F9 + 9*H[next(members(m))]).tolist()
            lookup.cache_clear()
    print("r4 q9: punctured body failures",n9,"of",16*9**6,
          "on those matrices: split cores by minimum number of extras (4=failed)",dict(core_hist),
          "splits needing a single opposite-tail term",q9_needs_single_tail,
          "full failures",q9_full_bad,"of",16*9**6*9**3*9**4,"first",first9,flush=True)
    print("r4 q27: punctured body failures",n27,"of",16*27**6,
          "fixed, split-independent rescues (E closer, both split terms, opposite pair)",
          dict(fixed27),"first unresolved matrix",first27,flush=True)

rank5()
rank4()
```
