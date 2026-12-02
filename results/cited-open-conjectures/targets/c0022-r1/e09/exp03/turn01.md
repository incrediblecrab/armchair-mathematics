```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction
import numpy as np

def div2(a, f):
    q = 0
    while a and a.bit_length() >= f.bit_length():
        j = a.bit_length() - f.bit_length()
        q ^= 1 << j
        a ^= f << j
    return q, a

def mul2(a, b):
    p = 0
    while b:
        if b & 1:
            p ^= a
        a <<= 1
        b >>= 1
    return p

def factors(n):
    rem = (1 << n) | 1
    fs = []
    f = 3
    while rem != 1:
        q, r = div2(rem, f)
        if r == 0:
            fs.append(f)
            rem = q
        f += 2
    return fs

def lift(n, f):
    m = f.bit_length() - 1
    hits = []
    for mask in range(1 << m):
        F = [((f >> j) & 1) + 2*((mask >> j) & 1) for j in range(m)] + [1]
        a = [-1] + [0]*(n-1) + [1]
        for j in range(n-m, -1, -1):
            t = a[j+m] % 4
            if t:
                for h, z in enumerate(F):
                    a[j+h] = (a[j+h] - t*z) % 4
        if not any(z % 4 for z in a):
            hits.append(F)
    assert len(hits) == 1
    return hits[0]

def component(n, F, t):
    m = len(F)-1
    q = 1 << t
    A = np.empty((n, m), dtype=np.int32)
    v = np.zeros(m, dtype=np.int32)
    v[0] = 1
    for j in range(n):
        A[j] = v
        v = (np.r_[0, v[:-1]] - v[-1]*np.array(F[:-1])) % q
    assert np.array_equal(v, A[0])
    shifts = t*np.arange(m, dtype=np.int32)
    steps = A @ (1 << shifts)
    chars = (np.arange(q**m, dtype=np.int32)[:, None] >> shifts) & (q-1)
    phases = (((4//q)*(chars @ A.T)) & 3).astype(np.uint8)
    carry = sum(1 << (2*j) for j in range(m)) if t == 2 else 0
    return steps, carry, phases

def nonlinear(n, fs, state):
    # Residues of C are multiples of g. For binary w, 2w belongs to C iff h divides w.
    g = h = 1
    for f, t in zip(fs, state):
        if t:
            g = mul2(g, f)
        if t == 2:
            h = mul2(h, f)
    basis = [g << j for j in range(n - g.bit_length() + 1)]
    return any(div2(a & b, h)[1] for a, b in combinations(basis, 2))

def layers(nb):
    ds = np.full(len(nb), -1, dtype=np.int16)
    ds[0] = 0
    front = np.array([0])
    r = 0
    while True:
        targets = nb[front].ravel()
        new = targets[ds[targets] == -1]
        if not new.size:
            break
        r += 1
        ds[new] = r
        front = np.flatnonzero(ds == r)
    assert np.all(ds >= 0)
    return ds, r

def intersections(nb, ds, d):
    b, c = [], []
    for r in range(d+1):
        ids = np.flatnonzero(ds == r)
        dn = ds[nb[ids]]
        back = np.count_nonzero(dn == r-1, axis=1)
        out = np.count_nonzero(dn == r+1, axis=1)
        diff = np.flatnonzero((back != back[0]) | (out != out[0]))
        if diff.size:
            def witness(j):
                ci, bi = int(back[j]), int(out[j])
                return int(ids[j]), (ci, nb.shape[1]-ci-bi, bi)
            return None, (r, witness(0), witness(diff[0]))
        b.append(int(out[0]))
        c.append(int(back[0]))
    return (b, c), None

def run(n):
    fs = factors(n)
    lifts = [lift(n, f) for f in fs]
    deg = [len(F)-1 for F in lifts]
    print("n =", n, "binary factor bitmasks =", fs,
          "Z4 lifts (constant first) =", lifts, flush=True)
    comps = {(j,t): component(n,F,t) for j,F in enumerate(lifts) for t in (1,2)}
    count = Counter()
    diam, gaps, passed, failures, arrays = (Counter() for _ in range(5))
    representatives = {}
    near_spectral = near_nonregular = None
    lee = np.array([0,1,2,1], dtype=np.uint8)
    for state in product(range(3), repeat=len(fs)):
        # 0 = whole component, 1 = (2), 2 = zero component.
        count["all"] += 1
        bits = sum(t*m for t,m in zip(state,deg))
        if bits > 16:
            continue
        count["index_ok"] += 1
        if not nonlinear(n, fs, state):
            continue
        count["nonlinear"] += 1
        N = 1 << bits
        s = np.zeros(n, dtype=np.int32)
        carry = off = 0
        parts = []
        for j,t in enumerate(state):
            if t:
                col, mask, phase = comps[j,t]
                s |= col << off
                carry |= mask << off
                off += t*deg[j]
                parts.append(phase)
        assert off == bits
        steps = np.r_[s, s ^ ((s & carry) << 1)]
        if 0 in steps or np.unique(steps).size != 2*n:
            continue
        count["simple_full_valency"] += 1
        steps = steps.astype(np.uint16)
        x = np.arange(N, dtype=np.uint16)[:, None]
        nb = (x ^ steps) ^ ((x & (steps & np.uint16(carry))) << 1)
        ds, d = layers(nb)
        diam[d] += 1

        # A quotient character pulls back to z in C^perp. Its phases on
        # the positive coordinate steps are exactly the coordinates of z.
        ph = np.zeros((1,n), dtype=np.uint8)
        for part in parts:
            ph = (ph[:,None,:] + part[None,:,:]).reshape(-1,n)
        hist = np.bincount(lee[ph & 3].sum(axis=1, dtype=np.int32))
        ws = tuple(map(int, np.flatnonzero(hist)))
        k = 2*n
        assert hist[0] == 1 and hist.sum() == N
        assert sum(int(hist[w])*(k-2*w)**2 for w in ws) == N*k
        gap = len(ws) - (d+1)
        assert gap >= 0
        gaps[gap] += 1
        if gap:
            rank = (gap, -d, state)
            if near_spectral is None or rank < near_spectral[0]:
                near_spectral = (rank, (state,N,d,ws))
            continue
        count["spectrum_ok"] += 1
        passed[d] += 1
        ia, bad = intersections(nb, ds, d)
        if bad is not None:
            failures[bad[0]] += 1
            rank = (-bad[0], -d, state)
            if near_nonregular is None or rank < near_nonregular[0]:
                near_nonregular = (rank, (state,N,d,ws,bad))
            continue
        count["DR"] += 1
        b,c = ia
        theta = k-2*ws[1]
        u = [Fraction(1)]
        for r in range(d):
            a = k-b[r]-c[r]
            u.append(((theta-a)*u[r] - c[r]*(u[r-1] if r else 0))/b[r])
        assert theta*u[d] == c[d]*u[d-1]+(k-c[d])*u[d]
        assert all(u[r] > u[r+1] for r in range(d))
        R = {i: i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1,d+1)}
        signs = []
        for i in range(d//2+1, d-1):
            D = tuple(i*i*(1-u[j])-j*j*(1-u[i]) for j in (d-1,d))
            signs.append((i, *map(str,D)))
            count["eligible_indices"] += 1
            if min(D) > 0:
                count["winning_indices"] += 1
                print("WIN: n,state,N,b,c,theta,u,i,D =", n,state,N,b,c,
                      theta,list(map(str,u)),i,tuple(map(str,D)), flush=True)
        key = (tuple(b[:-1]),tuple(c[1:]),theta)
        arrays[key] += 1
        representatives.setdefault(key, (state,N,ws,{i:str(v) for i,v in R.items()},signs))

    labels = ("all","index_ok","nonlinear","simple_full_valency","spectrum_ok",
              "DR","eligible_indices","winning_indices")
    print("counts:", {s:count[s] for s in labels})
    print("BFS diameters:", sorted(diam.items()), "spectral excess:", sorted(gaps.items()))
    print("spectral passes by diameter:", sorted(passed.items()),
          "first nonconstant layer:", sorted(failures.items()))
    if near_spectral:
        print("smallest positive spectral excess example (state,N,d,dual weights):",
              near_spectral[1])
    if near_nonregular:
        print("nonregular example (state,N,d,dual weights,(layer,(vertex,(c,a,b)),...)):",
              near_nonregular[1])
    for key in sorted(arrays):
        print("DR (b,c,theta1), count, (state,N,dual weights,R,D pairs):",
              key, arrays[key], representatives[key])
    print("DONE", n, flush=True)

for n in (15,21):
    run(n)
```
