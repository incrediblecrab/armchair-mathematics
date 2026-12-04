```python
# Enlarge the two-type menu to EVERY Boolean cubic on at most six bits.
# Build complete truth-table classes by restriction, not a random gate sample.
import numpy as np
from itertools import combinations, product
from math import factorial, isqrt

U = np.uint64

def mob(t, m):
    v = np.zeros(t.shape, dtype=np.int16)
    j = m
    while True:
        b = ((t >> U(j)) & U(1)).astype(np.int16)
        v += -b if (m ^ j).bit_count() % 2 else b
        if not j: return v
        j = (j-1) & m

def key(t, n):
    k = np.zeros(t.shape, dtype=np.int64)
    for S in combinations(range(n), 3):
        m = sum(1 << i for i in S)
        c = mob(t, m)
        assert np.all(abs(c) <= 4)
        k = 9*k + (4+c)
    return k

def sorted_slices(t, n):
    k = key(t, n)
    ix = k.argsort()
    t, k = t[ix], k[ix]
    ends = np.r_[0, np.flatnonzero(k[1:] != k[:-1])+1, len(k)]
    return t, k, ends

def orbit(v, n):
    x = np.array([v], dtype=np.uint64)
    def exchange(x, h, mask):
        d = (x ^ (x >> U(h))) & U(mask)
        return x ^ d ^ (d << U(h))
    # Coset representatives for each successive permutation group.
    for j in range(1, n):
        a = [x]
        for i in range(j):
            mask = sum(1 << m for m in range(1 << n)
                       if (m >> i)&1 and not (m >> j)&1)
            a.append(exchange(x, (1 << j)-(1 << i), mask))
        x = np.concatenate(a)
    for i in range(n):
        mask = sum(1 << m for m in range(1 << n) if not (m >> i)&1)
        x = np.concatenate([x, exchange(x, 1 << i, mask)])
    return np.unique(np.concatenate([x, x ^ U((1 << (1 << n))-1)]))

def classes(pending, n, expected):
    reps, count = [], 0
    while pending:
        v = pending.pop()
        reps.append(v)
        y = orbit(v, n)
        assert (2**(n+1)*factorial(n)) % len(y) == 0
        count += len(y)
        pending.difference_update(y.tolist())
    assert count == expected, (n, count, expected)
    print(n, 'bits: tables', count, 'NPN classes', len(reps), flush=True)
    return reps

a = np.arange(65536, dtype=np.uint64)
a = a[mob(a, 15) == 0]
assert len(a) == 12870
a, _, ends = sorted_slices(a, 4)
# h + x_new*(g-h) has degree <= 3 iff both slices are cubics
# and all cubic coefficients agree. Repeated truth tables cannot result.
a5 = np.concatenate([(v[:,None] | (v[None,:] << U(16))).ravel()
                     for l,r in zip(ends,ends[1:]) for v in [a[l:r]]])
r5 = classes(set(a5.tolist()), 5, len(a5))
a5, k5, ends = sorted_slices(a5, 5)
r5 = np.array(r5, dtype=np.uint64)
keys = key(r5, 5)
left, right = k5.searchsorted(keys), k5.searchsorted(keys, side='right')
# It suffices to normalize the lower slice: apply its change of coordinates
# (and, if needed, output complementation) to both slices simultaneously.
pending = set()
for v,l,r in zip(r5,left,right):
    pending.update((v | (a5[l:r] << U(32))).tolist())
total6 = sum(int(s)**2 for s in np.diff(ends))
r6 = classes(pending, 6, total6)

H = np.array([[(-1)**((j&m).bit_count()) for j in range(64)]
              for m in range(64)], dtype=np.int32)
gates = []
for v in r6:
    W = H @ np.array([1-2*((v>>j)&1) for j in range(64)], dtype=np.int32)
    assert np.all(W%16 == 0)
    m = np.flatnonzero(W)
    assert all(int(s).bit_count() <= 3 for s in m)
    # w=4*fhat.  Work with signed expectations; their derivatives
    # w.r.t. input signed means equal the derivatives in bit probabilities.
    c = (W[m]//16) * np.array([8**(3-int(s).bit_count()) for s in m],
                                dtype=np.int32)
    inc = []
    for i in range(6):
        j = (m & (1<<i)) != 0
        if j.any():
            inc.append((i, m[j] ^ (1<<i), c[j]))
    gates.append((v,m,c,inc))

def sign(x): return (x>0)-(x<0)
def radical(a,b,D):
    if b == 0 or D == 0: return sign(a)
    if a == 0 or sign(a) == sign(b): return sign(b)
    return sign(a)*sign(a*a-b*b*D)
def invariants(M):
    (a,b),(c,d) = M
    t, k = a+d, a*d-b*c
    return t,k,t*t-4*k
def ge(M,N):
    t,k,D = invariants(M)
    s,l,_ = invariants(N)
    return radical(t-s,1,D)>=0 and radical((t-s)*t+2*(l-k),t-s,D)>=0

I = np.indices((4,)*6, dtype=np.int8).reshape(6,-1)
def search(p,q):
    # No extra pin colours needed: every restriction is already represented
    # among the six-variable functions by padding it with dummy variables.
    X = np.array([8-p,p-8,8-q,q-8], dtype=np.int32)[I]
    z = np.ones((64,I.shape[1]), dtype=np.int32)
    for m in range(1,64):
        bit = m & -m
        z[m] = z[m^bit] * X[bit.bit_length()-1]
    targets = [256*(8-p), 256*(8-q)]
    rows = [{},{}]
    for v,m,c,inc in gates:
        F = c @ z[m]  # 2048 * output signed mean
        AF = abs(F)
        hit = np.flatnonzero((AF == targets[0]) | (AF == targets[1]))
        if not len(hit): continue
        A = np.zeros(len(hit), dtype=np.int32)
        B = np.zeros_like(A)
        for i,mi,ci in inc:
            G = abs(ci @ z[mi[:,None], hit])  # 256 * abs(derivative)
            assert G.max() <= 256
            sel = I[i,hit] < 2
            A += G*sel
            B += G*(~sel)
        for o,target in enumerate(targets):
            h = np.flatnonzero(AF[hit] == target)
            if not len(h): continue
            vals, first = np.unique(4096*A[h]+B[h], return_index=True)
            for value,j in zip(vals.tolist(), hit[h[first]].tolist()):
                row = divmod(value,4096)
                if row not in rows[o]:
                    rows[o][row] = (hex(v), tuple(I[:,j].tolist()), bool(F[j]!=target))
    fronts = []
    for d in rows:
        f, high = [], -1
        for a,b in sorted(d, reverse=True):
            if b>high:
                high=b
                f.append((a,b))
        fronts.append(f)
    matrices = list(product(*fronts))
    best = matrices[0]
    for M in matrices[1:]:
        if not ge(best,M): best=M
    assert all(ge(best,M) for M in matrices)
    return best,[rows[i][best[i]] for i in range(2)]

out = []
for p,q in combinations(range(1,9),2):
    M, witness = search(p,q)
    out.append((M,p,q,witness))
    print((p,q), M, flush=True)
best = out[0][0]
for M,*_ in out:
    if not ge(best,M): best=M
assert all(ge(best,M) for M,*_ in out)
print('Six-bit global optimum, codes [p,1-p,q,1-q]:')
for M,p,q,w in out:
    if ge(M,best): print(p,q,M,invariants(M),w)
t,k,D = invariants(best)
# Compare ((t+sqrt(D))/512)^2 with 3, exactly.
print('sign of rho^2-3:', radical(t*t+D-3*512**2,2*t,D))
```
