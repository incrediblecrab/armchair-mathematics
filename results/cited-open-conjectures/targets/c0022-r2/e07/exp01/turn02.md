```python
from collections import Counter
from fractions import Fraction
from math import prod
import numpy as np
import sympy as sp

def span(rows):
    v = [0]
    for r in rows:
        v += [x ^ r for x in v]
    return v

def columns(rows, n):
    return [sum(((r >> j) & 1) << h for h, r in enumerate(rows)) for j in range(n)]

def screened(rows, n, d):
    m = 1 << len(rows)
    ix = np.arange(m)
    W = np.zeros(m, dtype=np.uint32)
    W[0] = 1
    for v in columns(rows, n):
        W |= W[ix ^ v] << 1
    pc = np.array([i.bit_count() for i in range(65536)], dtype=np.uint8)
    def keep(z, t):
        s = pc[z & 65535] + pc[z >> 16] - 1
        return (s >= d) & (s <= d+t)
    A = W << 1
    B = W[0] | A
    one = {(int(f),) for f in ix[keep(B, 1)]}
    two = set()
    for f in range(m):
        g = ix[f:]
        z = B[f] | A[g] | (W[f ^ g] << 2)
        two.update((f, int(h)) for h in g[keep(z, 2)])
    return one, two

def automorphism_actions(rows, n):
    code = set(span(rows))
    w = min(x.bit_count() for x in code if x)
    blocks = sorted(x for x in code if x.bit_count() == w)
    inc = [sum(1 << h for h, b in enumerate(blocks) if (b >> j) & 1) for j in range(n)]
    base = sorted(range(n), key=lambda j: 1 - ((blocks[0] >> j) & 1))
    cells = [((1 << len(blocks))-1,)]
    counts = []
    def split(C, I):
        return tuple(v for a in C for v in (a & ~I, a & I) if v)
    for p in base:
        counts.append(tuple((a & inc[p]).bit_count() for a in cells[-1]))
        cells.append(split(cells[-1], inc[p]))

    # Backtrack only if all minimum-word incidence pattern multiplicities agree.
    # At a leaf verify preservation of the actual row span, not just the design.
    def step(C, i, q):
        I = inc[q]
        if all((a & I).bit_count() == h for a, h in zip(C, counts[i])):
            return split(C, I)
    def complete(C, image, available):
        i = len(image)
        if i == n:
            p = [0]*n
            for j, q in zip(base, image):
                p[j] = q
            if all(sum(1 << p[j] for j in range(n) if (r >> j) & 1) in code for r in rows):
                return p
            return None
        for q in available:
            D = step(C, i, q)
            if D is not None:
                p = complete(D, image+[q], [v for v in available if v != q])
                if p is not None:
                    return p
        return None

    perms, factors = [], []
    for i, p in enumerate(base):
        size = 1
        for q in base[i+1:]:
            D = step(cells[i], i, q)
            if D is not None:
                perm = complete(D, base[:i]+[q], [v for v in base[i:] if v != q])
                if perm is not None:
                    perms.append(perm)
                    size += 1
        factors.append(size)
    print("minimum-word design", (n, len(blocks), w),
          "full coordinate automorphism order", prod(factors),
          "nontrivial stabilizer factors", [h for h in factors if h > 1], flush=True)

    col = columns(rows, n)
    basispos, V = [], {0}
    for j, x in enumerate(col):
        if x not in V:
            basispos.append(j)
            V |= {z ^ x for z in V}
    orig = span([col[j] for j in basispos])
    assert len(orig) == 1 << len(rows)
    actions = []
    for p in perms:
        a = [0]*len(orig)
        for x, y in zip(orig, span([col[p[j]] for j in basispos])):
            a[x] = y
        assert all(a[x] == col[p[j]] for j, x in enumerate(col))
        actions.append(a)
    return actions

def orbit_reps(passed, actions):
    left = passed.copy()
    while left:
        rep = min(left)
        seen = [rep]
        left.remove(rep)
        for v in seen:
            for a in actions:
                if len(v) == 1:
                    h = (a[v[0]],)
                else:
                    x, y = a[v[0]], a[v[1]]
                    h = (x, y) if x <= y else (y, x)
                assert h in passed
                if h in left:
                    left.remove(h)
                    seen.append(h)
        yield rep, len(seen)

def graph_test(rows, n, fs):
    t = len(fs)
    N = n+t
    piv = {}
    for h, r in enumerate(rows):
        v = r | sum(((f >> h) & 1) << (n+j) for j, f in enumerate(fs))
        while v and v.bit_length()-1 in piv:
            v ^= piv[v.bit_length()-1]
        assert v
        piv[v.bit_length()-1] = v
    free = [j for j in range(N) if j not in piv]
    def quotient(v):
        for p in sorted(piv, reverse=True):
            if (v >> p) & 1:
                v ^= piv[p]
        return sum(((v >> p) & 1) << i for i, p in enumerate(free))
    gen = [quotient(1 << j) for j in range(N)]
    assert 0 not in gen and len(set(gen)) == N
    nbr = np.arange(1 << len(free), dtype=np.int32)[:, None] ^ np.array(gen, dtype=np.int32)
    dist = np.full(len(nbr), -1, dtype=np.int16)
    dist[0] = 0
    front = np.array([0])
    D = 0
    while True:
        new = np.unique(nbr[front])
        front = new[dist[new] == -1]
        if len(front) == 0:
            break
        D += 1
        dist[front] = D
    assert np.all(dist >= 0)
    b, c = [], []
    for i in range(D+1):
        nd = dist[nbr[dist == i]]
        inward, outward = (nd == i-1).sum(axis=1), (nd == i+1).sum(axis=1)
        if inward.min() != inward.max() or outward.min() != outward.max():
            vals = Counter(zip(map(int, inward), map(int, outward)))
            return False, (D, i, sorted(vals.items()))
        c.append(int(inward[0]))
        b.append(int(outward[0]))
    L = sp.zeros(D+1)
    for i in range(D+1):
        L[i,i] = N-b[i]-c[i]
        if i:
            L[i,i-1] = c[i]
        if i < D:
            L[i,i+1] = b[i]
    ev = sorted(L.eigenvals(), reverse=True)
    assert len(ev) == D+1 and ev[0] == N and all(e.is_Integer for e in ev)
    theta = int(ev[1])
    S = [Fraction(0), Fraction(1)]
    for i in range(1, D):
        S.append(S[i] + (N-(N-theta)*S[i] + c[i]*(S[i]-S[i-1]))/b[i])
    assert N-(N-theta)*S[D] + c[D]*(S[D]-S[D-1]) == 0
    I = range(D//2+1, D+1)
    scores = {i:str(i*i/S[i]) for i in I}
    gaps = {i:tuple(str(i*i*S[e]-e*e*S[i]) for e in (D-1, D)) for i in I if i < D-1}
    return True, (D, b[:-1], c[1:], theta, list(map(str, S)), scores, gaps)

rows23 = [0x149f << j for j in range(11)]
for name, n, d, rows in [
    ("G23", 23, 7, rows23),
    ("P22", 22, 6, [r & ((1 << 22)-1) for r in rows23]),
    ("R22", 22, 7, rows23[:10]+[0x63a]),
]:
    pools = screened(rows, n, d)
    print(name, "spectral survivors", [len(p) for p in pools], flush=True)
    actions = automorphism_actions(rows, n) if any(len(p)>1 for p in pools) else []
    for t, pool in enumerate(pools, 1):
        nr = total = dr = 0
        for fs, mult in orbit_reps(pool, actions):
            ok, data = graph_test(rows, n, fs)
            nr += 1
            total += mult
            dr += mult*ok
            print(name, "t", t, "row-basis masks", tuple(map(hex, fs)), "orbit", mult,
                  "DR: (D,b,c,theta1,S,T,gaps)" if ok else "NOT DR: (D,layer,((in,out),count))",
                  data, flush=True)
        assert total == len(pool)
        print(name, "t", t, "survivor orbits", nr, "DR maps up to appended swap", dr, flush=True)
```
