```python
from itertools import combinations_with_replacement
from math import comb
import numpy as np
import sympy as sp

z = sp.symbols("z")
triples = [t for t in combinations_with_replacement(range(1, 5), 3) if sum(t) <= 6]
triples.sort(key=lambda t: (sum(t), t))
assert len(triples) == 7

def mask(s):
    return sum(1 << (int(i)-1) for i in s)

def make_matroid(t, pappus):
    lines = "123 456 157 247 168 348 269 359".split()
    if pappus:
        lines.append("789")
    primal = np.array([min(3, a.bit_count()) for a in range(512)], dtype=np.int16)
    primal[[mask(s) for s in lines]] = 2
    primal = np.concatenate((primal, primal + 1))
    for i, count in zip((7, 8, 9), t):
        generators = 512 | mask(str(i))
        for _ in range(count):
            old = np.arange(len(primal))
            primal = np.concatenate((primal, np.minimum(primal+1, primal[old | generators])))
    N = len(primal)
    n = N.bit_length()-1
    assert primal[-1] == 4 and primal[(N-1)^63] == (3 if pappus else 4)
    sizes = np.fromiter((a.bit_count() for a in range(N)), np.int16, count=N)
    dual = sizes - 4 + primal[::-1]
    flat = np.ones(N, dtype=bool)
    cyclic = np.ones(N, dtype=bool)
    for i in range(n):
        step = 1 << i
        d = dual.reshape(-1, 2, step)
        flat.reshape(-1, 2, step)[:, 0] &= d[:, 0] < d[:, 1]
        p = primal.reshape(-1, 2, step)
        cyclic.reshape(-1, 2, step)[:, 1] &= p[:, 0] == p[:, 1]
    assert np.array_equal(flat, cyclic[::-1]) and flat[0] and flat[-1]
    return dual, flat, sizes

def chow(dual, flat, sizes):
    N = len(flat)
    n = N.bit_length()-1
    r = int(dual[-1])
    levels = [np.flatnonzero(flat & (dual == k)) for k in range(r+1)]
    F = np.zeros((N, r+1), dtype=np.int64)
    F[0, 0] = 1
    bound = 0
    H = [0]*(r+1)
    xH = [0]*(r+1)
    for k, ids in enumerate(levels):
        f = F[ids, :k+1]
        assert np.all(f >= 0) and np.array_equal(f, f[:, ::-1])
        # Each convolution coefficient is bounded by the total mass of its inputs.
        bound += len(ids)*(k+1)*int(f.max())
        assert bound < 2**63
        sign = (-1)**(r-k)
        for i, v in enumerate(f.sum(axis=0).tolist()):
            H[r-k+i] += sign*v
            xH[i] += sign*v
        if k == r:
            break
        sub = np.zeros((N, k+1), dtype=np.int64)
        sub[ids] = f
        for bit in range(n):
            pair = sub.reshape(-1, 2, 1 << bit, k+1)
            pair[:, 1] += pair[:, 0]
        for j in range(k+1, r+1):
            targets = levels[j]
            s = sub[targets]
            term = np.zeros((len(targets), j+1), dtype=np.int64)
            for e in range(j-k+1):
                term[:, e:e+k+1] += s
            F[targets, :j+1] += (-1)**(j-k+1)*term
    assert H[-1] == 0 and xH == [0] + H[:-1]
    H.pop()
    assert H == H[::-1]
    spanning = sizes[dual == r]
    mu = len(spanning) - 2*int(np.count_nonzero(spanning % 2))
    assert H[0] == (-1)**r * mu
    p = r-1
    residual = H[:]
    gamma = []
    for i in range(p//2+1):
        a = residual[i]
        gamma.append(a)
        for j in range(p-2*i+1):
            residual[i+j] -= a*comb(p-2*i, j)
    assert not any(residual) and min(gamma) > 0
    return H, gamma

def variations(signs):
    s = [sp.sign(v) for v in signs if v != 0]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    poly = sp.Poly.from_list(g[::-1], z, domain=sp.QQ)
    q = poly.sqf_part()
    chain = q.sturm()
    left = variations([(-1)**h.degree()*h.LC() for h in chain])
    right = variations([h.eval(0) for h in chain])
    return poly, q.degree(), (left, right), chain

by_rank = {}
for t in triples:
    previous = None
    for name in ("P", "N"):
        dual, flat, sizes = make_matroid(t, name == "P")
        H, g = chow(dual, flat, sizes)
        poly, sqdeg, V, chain = sturm(g)
        r = int(dual[-1])
        by_rank.setdefault(r, []).append((poly, chain, V))
        print(t, name, "rank", r, "flats", int(flat.sum()), "g", g,
              "sqdeg", sqdeg, "V", V, "H_low", H[:(r+1)//2], flush=True)
        if previous is not None:
            changed = np.flatnonzero(dual != previous)
            assert np.all((changed & 63) == 63) and np.all(dual[changed] == previous[changed]+1)
            print("  changed subset ranks:", len(changed), flush=True)
        previous = dual

for r, cases in by_rank.items():
    d = (r-1)//2
    cuts = {}
    for exponent in range(6, -21, -1):
        x = -sp.Integer(2)**exponent
        counts = set()
        for poly, chain, (left, right) in cases:
            if poly.eval(x) == 0:
                break
            counts.add(left-variations([h.eval(x) for h in chain]))
        else:
            if len(counts) == 1:
                cuts.setdefault(counts.pop(), []).append(exponent)
    chosen = [cuts[i][len(cuts[i])//2] if i in cuts else None for i in range(1, d)]
    print("rank", r, "shared separator exponents (-2^e), left to right:", chosen, flush=True)
```
