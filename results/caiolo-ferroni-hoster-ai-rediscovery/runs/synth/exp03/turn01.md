```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np
import sympy as sp

p = 5
FULL = (1 << (p + 1)) - 1
B, N, u, v = sp.symbols("b N u v")

@lru_cache(None)
def hyperplanes(d):
    ans = []
    eye = np.eye(d, dtype=np.int64)
    for i in range(d):
        keep = [j for j in range(d) if j != i]
        for tail in product(range(p), repeat=d-i-1):
            n = np.array((0,)*i + (1,) + tail, dtype=np.int64)
            basis = eye[keep].copy()
            basis[:, i] = -n[keep] % p
            ans.append((n, keep, basis))
    return ans

def gram_type(g):
    r, det = 0, 1
    while g.size:
        diag = np.flatnonzero(g.diagonal())
        if len(diag):
            i = int(diag[0])
            rest = [j for j in range(len(g)) if j != i]
            a = int(g[i, i])
            c = g[rest, i]
            g = (g[np.ix_(rest, rest)] - pow(a, -1, p)*np.outer(c, c)) % p
            r += 1
            det = det*a % p
        else:
            nz = np.argwhere(g)
            if not len(nz):
                break
            i, j = map(int, nz[0])
            rest = [k for k in range(len(g)) if k not in (i, j)]
            a = int(g[i, j])
            c, e = g[rest, i], g[rest, j]
            g = (g[np.ix_(rest, rest)] -
                 pow(a, -1, p)*(np.outer(c, e)+np.outer(e, c))) % p
            r += 2
            det = -det*a*a % p
    return r, (1 if det in (1, 4) else -1)

def core(kind):
    d0 = 5 if kind == "square5" else 6
    g = np.zeros((d0, d0), dtype=np.int64)
    for i in (0, 2):
        g[i, i+1] = g[i+1, i] = 3  # 2*3 = 1 mod 5
    if kind == "square5":
        g[4, 4] = 1
    elif kind == "split6":
        g[4, 5] = g[5, 4] = 3
    else:
        g[4, 4], g[5, 5] = 1, 3  # x5^2 - 2*x6^2
    e = np.eye(d0, dtype=np.int64)
    a, c = e[0], e[1 if d0 == 5 else 2]
    marks = [(i, (a+i*c) % p) for i in range(p)] + [(p, c)]
    down, valid = {}, {}

    def visit(g, marks):
        d = len(g)
        r, s = gram_type(g)
        tr = sum(1 << i for i, x in marks)
        rad = sum(1 << i for i, x in marks if not np.any((g @ x) % p))
        # The marked subspace is identified pointwise. Modulo the radical,
        # Witt extension applies; radical dimension and its marked trace
        # determine the remaining degenerate part.
        key = (d, r, s, tr, rad)
        if key in down:
            return key
        covers = Counter()
        for n, keep, basis in hyperplanes(d):
            m = [(i, x[keep]) for i, x in marks if int(n @ x) % p == 0]
            h = basis @ g @ basis.T % p
            covers[visit(h, m)] += 1
        counts = Counter()
        for k, mult in covers.items():
            for j, number in down[k].items():
                counts[j] += mult*number
        for j, number in counts.items():
            div = (p**(d-j[0])-1)//(p-1)
            assert number % div == 0
            counts[j] = number//div
        counts[key] = 1
        down[key] = counts
        if d == 0:
            valid[key] = True
        elif d == 1:
            valid[key] = bool(tr or r == 0 or (kind == "square5" and s == 1))
        else:
            valid[key] = sum(m for j, m in covers.items() if valid[j]) >= 2
        return key

    top = visit(g, marks)
    assert valid[top]
    for k in range(d0+1):
        gauss = sp.prod(p**(d0-i)-1 for i in range(k)) // sp.prod(p**(k-i)-1 for i in range(k))
        assert sum(m for j, m in down[top].items() if j[0] == k) == gauss
    inc = {k: {j:m for j,m in row.items() if valid[j]}
           for k,row in down.items() if valid[k]}
    print(kind, "core flats by rank:",
          [sum(m for j,m in inc[top].items() if j[0] == k) for k in range(d0+1)],
          flush=True)
    return top, inc

def grid(row, b, n):
    # Each entry gives rank, trace and lower-type counts for ONE grid flat.
    ranks, traces, inc = [], [], []
    def add(rank, tr, lower):
        k = len(inc)
        ranks.append(rank)
        traces.append(tr)
        inc.append({**lower, k:1})
        return k
    bot = add(0, 0, {})
    aff = add(1, 0, {bot:1})
    D = [add(1, 1 << i, {bot:1}) for i in range(p+1)]
    un = add(2, 0, {bot:1, aff:b})
    marked = [add(2, 1 << i, {bot:1, aff:n if i == row else b, D[i]:1})
              for i in range(p+1)]
    inf = add(2, FULL, {bot:1, **{i:1 for i in D}})
    add(3, FULL, {bot:1, aff:b*n, un:n*(n-p), inf:1,
                  **{i:1 for i in D},
                  **{j:(b if i == row else n) for i,j in enumerate(marked)}})
    return ranks, traces, inc

def gamma(coretop, ci, row, b, n):
    jr, jt, ji = grid(row, b, n)
    states = []
    for k in ci:
        tr = k[3]
        ir = 2 if tr == FULL else int(tr != 0)
        for j in range(len(jr)):
            rank = k[0] + jr[j] - ir
            if tr == jt[j] and 0 < rank < 6 and ji[-1].get(j,0):
                states.append((rank, k, j))
    # Count chains in the proper part, including flat-rank selections with gaps.
    flags = [1]+[0]*31
    dp = {}
    for rank,k,j in sorted(states):
        bit = 1 << (rank-1)
        vec = [0]*bit
        vec[0] = 1
        for h, ch in ci[k].items():
            for i, cj in ji[j].items():
                old = dp.get((h,i))
                if old is not None:
                    off, vals = old
                    mult = ch*cj
                    for t,z in enumerate(vals, off):
                        vec[t] += mult*z
        dp[k,j] = bit,vec
        mult = ci[coretop][k]*ji[-1][j]
        for t,z in enumerate(vec, bit):
            flags[t] += mult*z
    assert flags[1] == b*n + sum(m for k,m in ci[coretop].items() if k[0] == 1)
    h = flags.copy()
    for i in range(5):
        for mask in range(32):
            if mask & (1 << i):
                h[mask] -= h[mask ^ (1 << i)]
    assert min(h) >= 0
    return tuple(sum(h[31 ^ s] for s in range(16)
                     if s.bit_count() == k and not (s & (s << 1)))
                 for k in range(3))

def run(kind, alignments):
    top, inc = core(kind)
    for row in alignments:
        data = {(b,n):gamma(top,inc,row,b,n) for b in (2,3) for n in (7,11,13)}
        G = []
        for j in range(3):
            A,C = [sp.interpolate([(n,data[b,n][j]) for n in (7,11,13)],N)
                   for b in (2,3)]
            G.append(sp.expand(A+(B-2)*(C-A)))
        check = gamma(top,inc,row,5,17)
        assert tuple(g.subs({B:5,N:17}) for g in G) == check
        delta = sp.expand(G[1]**2-4*G[0]*G[2])
        print(kind, "row",row,"gamma polys",list(map(str,G)), flush=True)
        print("  (b,N)=(2,7):",data[2,7],"D =",
              delta.subs({B:2,N:7}), flush=True)
        # Cover the full parameter range: small b separately, then b>=5.
        pieces = [{B:i,N:p+v} for i in range(2,p)] + [{B:p+u,N:p+u+v}]
        cert = []
        for sub in pieces:
            co = sp.Poly(delta.subs(sub,simultaneous=True),u,v)
            cert.append((int(co.coeff_monomial(1)),min(map(int,co.coeffs()))))
        print("  (constant, smallest nonzero coefficient) per domain:",cert, flush=True)

run("square5", (0,1,2))
run("split6", (0,))
run("nonsplit6", (0,))
```
