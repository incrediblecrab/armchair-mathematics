```python
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
from math import isqrt
from typing import NamedTuple
import networkx as nx
import numpy as np
import sympy as sp

Q = 1 << 48
W = 1 << 72
X = sp.Symbol("x")

def adjacency(G):
    return tuple(sum(1 << v for v in G[u]) for u in range(len(G)))

def edges(A):
    return [(u, v) for u, mask in enumerate(A)
            for v in range(u + 1, len(A)) if mask >> v & 1]

def spectrum_guess(A):
    M = np.zeros((len(A), len(A)))
    for u, v in edges(A):
        M[u, v] = M[v, u] = 1
    return np.linalg.eigvalsh(M)

def matching_oracle(A):
    @lru_cache(None)
    def coeff(mask):
        if not mask:
            return (1,)
        bit = mask & -mask
        rest = mask ^ bit
        out = list(coeff(rest))
        nbr = A[bit.bit_length() - 1] & rest
        while nbr:
            w = nbr & -nbr
            nbr ^= w
            sub = coeff(rest ^ w)
            if len(out) == len(sub):
                out.append(0)
            for j, c in enumerate(sub, 1):
                out[j] -= c
        return tuple(out)
    return coeff

def dense(c, n):
    out = [0] * (n + 1)
    for j, v in enumerate(c):
        out[2*j] = v
    return tuple(out)

@lru_cache(60000)
def nge(f, t, q):
    # Descartes on q^deg(f) f((t+z)/q), exact since all roots are real.
    b = [f[0]]
    scale = 1
    for c in f[1:]:
        scale *= q
        b.append(t*b[-1] + scale*c)
        for j in range(len(b)-2, 0, -1):
            b[j] += t*b[j-1]
    signs = [v > 0 for v in b if v]
    null = 0
    while b[-1-null] == 0:
        null += 1
    return null + sum(i != j for i, j in zip(signs, signs[1:]))

def isolate(f, rank, guess, q=Q):
    # Return floor(q*lambda_rank); the floating guess makes no decisions.
    t = round(float(guess)*q)
    step = 1
    if nge(f, t, q) >= rank:
        a = t
        while nge(f, t+step, q) >= rank:
            step *= 2
        b = t + step
    else:
        b = t
        while nge(f, t-step, q) < rank:
            step *= 2
        a = t - step
    while b-a > 1:
        m = (a+b)//2
        if nge(f, m, q) >= rank:
            a = m
        else:
            b = m
    return a

def comet(n, k):
    ell = n - 2*k
    G = nx.path_graph(ell)
    for j in range(k):
        G.add_edge(0, ell+j)
        G.add_edge(ell-1, ell+k+j)
    return adjacency(G)

def top_two(f, A):
    e = spectrum_guess(A)
    return isolate(f, 1, e[-1]), isolate(f, 2, e[-2])

comets = {}
bounds = {}
for n in (29, 30):
    rows = []
    for k in range((n-2)//2+1):
        A = comet(n, k)
        oracle = matching_oracle(A)
        f = dense(oracle((1 << n)-1), n)
        oracle.cache_clear()
        a, b = top_two(f, A)
        rows.append((a-b-1, a-b+1, k, a, b))
    comets[n] = rows
    best = min(rows, key=lambda row: row[1])
    bounds[n] = min(row[0] for row in rows), best[1]
    print("COMET n,L*Q,U*Q,k,floor(Q*l1),floor(Q*l2),other_min_lower*Q",
          n, *bounds[n], *best[2:], min(r[0] for r in rows if r != best), flush=True)

class Half(NamedTuple):
    A: tuple
    f: tuple
    a: int
    N: int
    unlocked: bool

halves = {}
cell_rep = {}
gcd_checks = set()
for h in (14, 15):
    group = []
    for G in nx.nonisomorphic_trees(h):
        A = adjacency(G)
        oracle = matching_oracle(A)
        c = oracle((1 << h)-1)
        oracle.cache_clear()
        f = dense(c, h)
        a = isolate(f, 1, spectrum_guess(A)[-1])
        assert nge(f, a, Q) == 1 and nge(f, a+1, Q) == 0
        N = a*a//(Q*Q)
        if (a+1)**2 > (N+1)*Q*Q:
            # c is the squared-root polynomial, with zero factors removed.
            N += int(nge(c, N+1, 1) > 0)
        ref = cell_rep.setdefault(a, f)
        if ref != f and (ref, f) not in gcd_checks:
            p = sp.Poly.from_list(ref, X, domain=sp.ZZ)
            s = sp.Poly.from_list(f, X, domain=sp.ZZ)
            d = tuple(map(int, p.gcd(s).all_coeffs()))
            assert nge(d, a, Q) == 1 and nge(d, a+1, Q) == 0, ("cell collision", a)
            gcd_checks.add((ref, f))
        group.append(Half(A, f, a, N, N >= max(m.bit_count() for m in A)+1))
    halves[h] = sorted(group, key=lambda H: H.a)
    print("HALVES h,total,unlocked,distinct_radii", h, len(group),
          sum(H.unlocked for H in group), len({H.a for H in group}), flush=True)

def interval_eval(f, a, q):
    # Numerator endpoints with common denominator q^deg(f).
    lo = hi = f[0]
    scale = 1
    for c in f[1:]:
        scale *= q
        lo = lo*(a + (lo < 0)) + c*scale
        hi = hi*(a + (hi > 0)) + c*scale
    return lo, hi

@lru_cache(None)
def ports(H):
    h = len(H.A)
    oracle = matching_oracle(H.A)
    mask = (1 << h)-1
    groups = {}
    for u in range(h):
        fdel = dense(oracle(mask ^ (1 << u)), h-1)
        groups.setdefault(fdel, []).append(u)
    oracle.cache_clear()
    df = tuple((h-i)*c for i, c in enumerate(H.f[:-1]))
    dl, dh = interval_eval(df, H.a, Q)
    assert dl > 0
    out = []
    for fdel, us in groups.items():
        vl, vh = interval_eval(fdel, H.a, Q)
        assert vh > 0
        low = max(0, vl*W//dh)
        high = (vh*W + dl-1)//dl
        out.append((us[0], len(us), low, high, fdel))
    return out

def pair_count(A, B, same, key):
    def total(locked_only):
        left = Counter(key(h) for h in A if not locked_only or not h.unlocked)
        if same:
            return sum(v*(v-1)//2 for v in left.values())
        right = Counter(key(h) for h in B if not locked_only or not h.unlocked)
        return sum(v*right[k] for k, v in left.items())
    return total(False) - total(True)

def conv(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, c in enumerate(p):
        for j, d in enumerate(q):
            out[i+j] += c*d
    return out

for n in (29, 30):
    A, B = halves[n-15], halves[15]
    same = n == 30
    cells = [H.a for H in B]
    pre = (pair_count(A, B, same, lambda H: H.N)
           - pair_count(A, B, same, lambda H: H.a))
    L, U = bounds[n]
    cutoff = (U*(W//Q))**2
    nr = npclass = nphysical = survive = survivephysical = 0
    minlow = minhigh = bestjoin = None
    floors = Counter()
    for i, H in enumerate(A):
        start = bisect_left(cells, H.a-U)
        if same:
            start = max(start, i+1)
        for j in range(start, bisect_right(cells, H.a+U)):
            K = B[j]
            if H.N != K.N or not (H.unlocked or K.unlocked) or H.a == K.a:
                continue
            d = abs(H.a-K.a)
            assert d != U, ("radius boundary needs refinement", n, H, K)
            assert d+1 <= U
            nr += 1
            floors[H.N] += 1
            for u, mult, wl, wh, fu in ports(H):
                for v, mult2, zl, zh, fv in ports(K):
                    npclass += 1
                    nphysical += mult*mult2
                    low, high = wl*zl, wh*zh
                    minlow = low if minlow is None else min(low, minlow)
                    minhigh = high if minhigh is None else min(high, minhigh)
                    if low >= cutoff:
                        continue
                    assert high < cutoff, ("weight boundary needs refinement", n, u, v)
                    survive += 1
                    survivephysical += mult*mult2
                    joined = conv(H.f, K.f)
                    for t, c in enumerate(conv(fu, fv), 2):
                        joined[t] -= c
                    h = len(H.A)
                    adj = list(H.A) + [m << h for m in K.A]
                    adj[u] |= 1 << (h+v)
                    adj[h+v] |= 1 << u
                    a, b = top_two(tuple(joined), tuple(adj))
                    rec = (a-b+1, a-b-1, a, b, edges(H.A), u, edges(K.A), v)
                    if bestjoin is None or rec < bestjoin:
                        bestjoin = rec
    print("SECTOR n,pre_radius,radius_pass,by_floor,port_classes,physical_ports,"
          "weight_pass_classes,weight_pass_physical", n, pre, nr, sorted(floors.items()),
          npclass, nphysical, survive, survivephysical, flush=True)
    if minlow is not None:
        # Endpoints for W times the minimum Perron-coordinate product.
        print("MIN_PRODUCT n,lower*W,upper*W,U*W", n, isqrt(minlow),
              isqrt(minhigh)+1, U*(W//Q), flush=True)
    if bestjoin is not None:
        print("BEST_JOIN upper*Q,lower*Q,a,b,left_edges,u,right_edges,v", bestjoin)
        if bestjoin[0] < L:
            print("COUNTEREXAMPLE comet_rows", comets[n])
    else:
        print("NO JOIN REQUIRES ROOT ISOLATION", n, flush=True)
```
