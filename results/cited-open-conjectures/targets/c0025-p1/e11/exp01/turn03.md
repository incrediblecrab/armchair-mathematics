```python
from collections import Counter
from fractions import Fraction
import numpy as np

def orbit(start, permutations):
    todo = [int(start)]
    seen = set(todo)
    for x in todo:
        for p in permutations:
            y = int(p[x])
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen

def kernel(A, q):
    A = A.copy() % q
    piv = []
    for j in range(A.shape[1]):
        i = len(piv)
        nz = np.flatnonzero(A[i:, j])
        if not len(nz):
            continue
        k = i + nz[0]
        A[[i, k]] = A[[k, i]]
        A[i] = A[i] * pow(int(A[i, j]), -1, q) % q
        c = A[:, j].copy()
        c[i] = 0
        A = (A - c[:, None]*A[i]) % q
        piv.append(j)
    free = sorted(set(range(A.shape[1])) - set(piv))
    B = np.zeros((len(free), A.shape[1]), dtype=np.int16)
    B[:, free] = np.eye(len(free), dtype=np.int16)
    B[:, piv] = -A[:len(piv), free].T % q
    return B

def unitary(q):
    d = next(x for x in range(2, q) if pow(x, (q-1)//2, q) == q-1)
    Q = q*q
    z = np.arange(Q, dtype=np.int32)
    x, y = z % q, z // q
    bar = (x + q*((-y) % q)).astype(np.uint8)
    neg = ((-x) % q + q*((-y) % q)).astype(np.uint8)
    add = ((x[:, None]+x) % q + q*((y[:, None]+y) % q)).astype(np.uint8)
    mul = ((x[:, None]*x+d*y[:, None]*y) % q
           + q*((x[:, None]*y+y[:, None]*x) % q)).astype(np.uint8)
    norm = mul[z, bar]
    w3 = np.array([1, Q, Q**2], dtype=np.int32)

    def unit_vectors(n):
        w = w3[:n]
        a = ((np.arange(Q**n, dtype=np.int32)[:, None] // w) % Q).astype(np.uint8)
        a = a[norm[a].sum(axis=1) % q == 1]
        lookup = np.full(Q**n, -1, dtype=np.int32)
        lookup[a @ w] = np.arange(len(a), dtype=np.int32)
        return a, lookup

    V, vi = unit_vectors(3)
    U, ui = unit_vectors(2)
    m, n = len(U), len(U)*len(V)
    assert m == q*(q*q-1) and n == q**3*(q**3+1)*(q*q-1)
    def dot(a, b):
        p = mul[bar[a], b]
        return add[add[p[:, 0], p[:, 1]], p[:, 2]]
    def cross(a, b):
        return add[mul[np.roll(a, -1, axis=1), np.roll(b, -2, axis=1)],
                   neg[mul[np.roll(a, -2, axis=1), np.roll(b, -1, axis=1)]]]

    # Complete each possible first column a to a special unitary frame [a,b0,c0].
    scale = np.array([0] + [next(t for t in range(Q) if int(norm[t])*s % q == 1)
                             for s in range(1, q)], dtype=np.uint8)
    b0 = np.zeros_like(V)
    done = np.zeros(len(V), dtype=bool)
    for i, j in ((0, 1), (1, 2), (2, 0)):
        s = (norm[V[:, i]] + norm[V[:, j]]) % q
        k = ~done & (s != 0)
        b0[k, i] = mul[scale[s[k]], neg[bar[V[k, j]]]]
        b0[k, j] = mul[scale[s[k]], bar[V[k, i]]]
        done |= k
    c0 = bar[cross(V, b0)]
    assert done.all() and np.all(dot(b0, b0) == 1) and np.all(dot(V, b0) == 0)
    assert np.all(dot(c0, c0) == 1) and np.all(dot(c0, b0) == 0)

    def decode(ids):
        i, j = np.divmod(ids, m)
        u, v = U[j, 0, None], U[j, 1, None]
        b = add[mul[b0[i], u], mul[c0[i], v]]
        c = add[mul[b0[i], neg[bar[v]]], mul[c0[i], bar[u]]]
        return V[i], b, c

    def encode(a, b):
        i = vi[a @ w3]
        assert np.all(i >= 0)
        j = ui[dot(b0[i], b).astype(np.int32) + Q*dot(c0[i], b).astype(np.int32)]
        assert np.all(j >= 0)
        return i*m+j

    # Right product by [[v,-bar(w)],[w,bar(v)]] on SU2.
    def right(v, w):
        a, b = U.T
        c = add[mul[a, v], neg[mul[bar[b], w]]]
        e = add[mul[b, v], mul[bar[a], w]]
        p = ui[c.astype(np.int32)+Q*e.astype(np.int32)]
        assert np.all(p >= 0)
        return p

    e2 = int(ui[1])
    first = max((len(orbit(e2, [right(v, w)])), j)
                for j, (v, w) in enumerate(U) if w == 0)[1]
    generators = [first]
    perms = [right(*U[first])]
    for j, (v, w) in enumerate(U):
        p = right(v, w)
        if len(orbit(e2, perms+[p])) == m:
            generators.append(j)
            perms.append(p)
            break
    assert len(orbit(e2, perms)) == m

    left_small = []
    bar_perms = []
    for j in generators:
        v, w = U[j]
        W = V.copy()
        W[:, 1] = add[mul[bar[v], V[:, 1]], mul[bar[w], V[:, 2]]]
        W[:, 2] = add[mul[neg[w], V[:, 1]], mul[v, V[:, 2]]]
        left_small.append(vi[W @ w3])
        bar_perms.append(right(bar[v], bar[w]))
    cycle_small = vi[np.roll(V, -1, axis=1) @ w3]
    assert len(orbit(vi[1], left_small + [cycle_small])) == len(V)
    # The generators contain the whole first-vector stabilizer and act transitively
    # on first vectors, so they generate SU3, not just a subgroup.
    frob = np.empty(n, dtype=np.int32)
    cycle = np.empty_like(frob)
    left = [np.empty_like(frob) for _ in generators]
    for lo in range(0, n, 32768):
        sl = slice(lo, min(n, lo+32768))
        ids = np.arange(sl.start, sl.stop, dtype=np.int32)
        a, b, c = decode(ids)
        assert np.array_equal(encode(a, b), ids)
        i, k = ids//m, vi[b @ w3]
        frob[sl] = encode(bar[a], bar[b])
        cycle[sl] = encode(np.roll(b, -1, axis=1), np.roll(c, -1, axis=1))
        for L, s in zip(left, left_small):
            L[sl] = encode(V[s[i]], V[s[k]])

    def fixed(rep, outer):
        a, b, c = decode(np.array([rep], dtype=np.int32))
        A = np.stack((a[0], b[0], c[0]), axis=1).astype(np.int16)
        X, Y = A % q, A // q
        h = np.zeros((7, 7), dtype=np.int16)
        t = -1 if outer else 1
        h[0, 0], h[1:4, 1:4], h[1:4, 4:] = t, X, t*d*Y
        h[4:, 1:4], h[4:, 4:] = Y, t*X
        counts = []
        for sign in (1, -1):
            B = kernel(h-sign*np.eye(7, dtype=np.int16), q)
            hits = 0
            powers = q**np.arange(len(B), dtype=np.int32)
            for lo in range(0, q**len(B), 32768):
                ids = np.arange(lo, min(q**len(B), lo+32768), dtype=np.int32)
                coeff = ((ids[:, None]//powers) % q).astype(np.int16)
                v = coeff @ B % q
                vals = (d*v[:, 0]**2 - (v[:, 1:4]**2).sum(axis=1)
                        + d*(v[:, 4:]**2).sum(axis=1)) % q
                hits += int(np.count_nonzero(vals == d))
            assert hits % 2 == 0
            counts.append(hits//2)
        return tuple(counts)

    hist, rows = Counter(), Counter()
    for outer in (False, True):
        available = np.ones(n, dtype=bool)
        remaining, cursor = n, 0
        rp = bar_perms if outer else perms
        while remaining:
            cursor += int(np.argmax(available[cursor:]))
            assert available[cursor]
            fp, fm = fixed(cursor, outer)
            frontier = np.array([cursor], dtype=np.int32)
            available[cursor] = False
            size = 1
            while len(frontier):
                nxt = []
                for j, table in enumerate([frob, cycle] + left):
                    keys = table[frontier]
                    if j >= 2:
                        r = keys % m
                        keys = keys-r+rp[j-2][r]
                    fresh = keys[available[keys]]
                    if len(fresh):
                        available[fresh] = False
                        nxt.append(fresh)
                if not nxt:
                    break
                frontier = np.concatenate(nxt)
                size += len(frontier)
            assert fp+fm > 0 and (2*n) % size == 0
            remaining -= size
            hist[fp+fm] += size
            rows[int(outer), size, fp, fm] += 1
        assert not available.any()
    degree = q**3*(q**3-1)//2
    assert sum(hist.values()) == 2*n and hist[degree] == 1
    assert sum(f*c for f, c in hist.items()) % (2*n) == 0
    delta = 1 - sum(Fraction(c, 2*n*f) for f, c in hist.items())
    assert (delta*degree*2*n).denominator == 1
    if q == 3:
        assert delta == Fraction(448, 1053)
    print("SU:2 q", q, "degree", degree, "|H|", 2*n, "H-classes", sum(rows.values()))
    print("(outer, size, +fixed, -fixed): multiplicity", sorted(rows.items()))
    print("fixed lines: stabilizer elements", sorted(hist.items()))
    print("delta", delta, "excess", delta-Fraction(89, 325), flush=True)

for q in (3, 5, 7):
    unitary(q)
```
