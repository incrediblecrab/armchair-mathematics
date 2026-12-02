```python
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, lcm, prod
from fractions import Fraction
import numpy as np

def simplex(r, m):
    if not r:
        yield ()
    else:
        for i in range(m + 1):
            for tail in simplex(r - 1, m - i):
                yield (i,) + tail

def partitions(r, m, cap):
    if not r:
        yield ()
    else:
        for i in range(min(m, cap) + 1):
            for tail in partitions(r - 1, m - i, i):
                yield (i,) + tail

def columns(g):
    j = -1
    out = []
    for h in g:
        j += h + 1
        out.append(j)
    return tuple(out)

def elementary(xs, k):
    e = [1] + [0] * k
    for x in xs:
        for i in range(k, 0, -1):
            e[i] += x * e[i-1]
    return e

def power_coeffs(values):
    d = len(values) - 1
    c = [0] * (d + 1)
    falling = [1]
    for h in range(d + 1):
        a, rem = divmod(values[0], factorial(h))
        assert rem == 0
        for i, u in enumerate(falling):
            c[i] += a * u
        falling = [u - h*v for u, v in zip([0] + falling, falling + [0])]
        values = [b-a for a, b in zip(values, values[1:])]
    assert c == c[::-1]
    return c[:d//2+1]

def minor_layers(r, d, sets, use_differences):
    # Evaluate (8.1) at x=1,a=z,b=tz; extract z^d by signed radix digits.
    D = comb(r, 2)
    L = max(K[-1] for K in sets)
    N = L + r - 1
    w = max(map(sum, sets))
    bound = factorial(r) * (1 + N*max(1, d))**(D+w)
    if use_differences:
        bound <<= w
    bits = (4*bound).bit_length()
    B = 1 << bits
    mask = (1 << (bits*(d+1))) - 1
    shift = bits*d
    vals = [[] for _ in sets]
    for t in range(d+1):
        P = []
        for n in range(N+1):
            u = 1
            for h in range(1, n):
                u = (u * (1 + B*(h + (n-h)*t))) & mask
            P.append(u)
        rows = []
        for i in range(r):
            v = P[i:i+L+1]
            if use_differences:
                row = []
                while v:
                    row.append(v[0])
                    v = [(y-x) & mask for x,y in zip(v,v[1:])]
                rows.append(row)
            else:
                rows.append(v)

        @lru_cache(None)
        def det(K):
            if not K:
                return 1
            row = rows[len(K)-1]
            return sum((-1 if (len(K)-1-i) % 2 else 1) *
                       row[k] * det(K[:i]+K[i+1:]) for i,k in enumerate(K)) & mask

        for K, v in zip(sets, vals):
            u = ((det(K) + (1 << (shift-1))) >> shift) & (B-1)
            v.append(u if u < B//2 else u-B)
        det.cache_clear()
    return [power_coeffs(v) for v in vals]

def experiment(r, d):
    D = comb(r, 2)
    q = d-D
    m = 2*q
    parts = sorted(partitions(r,m,m), key=lambda x:(sum(x),x))
    Ks = [tuple(i+x for i,x in enumerate(reversed(lam))) for lam in parts]
    ix = {K:i for i,K in enumerate(Ks)}
    ip = {lam:i for i,lam in enumerate(parts)}
    f = [prod(factorial(k) for k in K) for K in Ks]
    H = lcm(*f)

    # Cauchy-Binet in the binomial(j,k) basis. After multiplying by H,
    # residual coordinates use alternants of monic falling factorials.
    raw = minor_layers(r,d,Ks,True)
    residual = np.array([[v*(H//s) for v in vs] for vs,s in zip(raw,f)], dtype=object)

    @lru_cache(None)
    def mul_elementary(K, h):
        out = []
        for nraise in range(h+1):
            for R in combinations(range(r), nraise):
                U = tuple(k+(i in R) for i,k in enumerate(K))
                if any(a >= b for a,b in zip(U,U[1:])):
                    continue
                a = elementary((k for i,k in enumerate(K) if i not in R),
                               h-nraise)[-1]
                if a:
                    out.append((ix[U], a))
        return out

    # e_h times an alternant: use j*(j)_k=(j)_(k+1)+k*(j)_k.
    # Products of elementary functions indexed by conjugate partitions
    # are unitriangular in the chosen ordering.
    expansions = [{0:1}]
    parent = [(0,0)]
    for i,lam in enumerate(parts[1:], 1):
        h = lam.count(lam[0])
        k = ip[tuple(v-(a<h) for a,v in enumerate(lam))]
        parent.append((k,h))
        exp = {}
        for j,c in expansions[k].items():
            for u,a in mul_elementary(Ks[j],h):
                exp[u] = exp.get(u,0) + c*a
        assert max(exp) == i and exp[i] == 1
        expansions.append(exp)
    coeff = residual.copy()
    for i in reversed(range(len(parts))):
        coeff[i] = residual[i].copy()
        for u,a in expansions[i].items():
            residual[u] -= a*coeff[i]
    assert not residual.any()

    G = list(simplex(r,m))
    ig = {g:i for i,g in enumerate(G)}
    vals = np.empty((len(G), d//2+1), dtype=object)
    for start in range(0,len(G),256):
        block = []
        for g in G[start:start+256]:
            e = elementary(columns(g),r)
            v = [1]
            for k,h in parent[1:]:
                v.append(v[k]*e[h])
            block.append(v)
        vals[start:start+len(block)] = np.array(block,dtype=object) @ coeff

    # Independent extraction from an ordinary minor, with no index differences.
    gtest = tuple(i%2+1 for i in range(r))
    assert sum(gtest) <= m
    J = columns(gtest)
    V = prod(b-a for a,b in combinations(J,2))
    direct = minor_layers(r,d,[J],False)[0]
    assert all(H*c == V*v for c,v in zip(direct,vals[ig[gtest]]))

    A = vals
    moves = []
    for i in range(r):
        dest = np.array([j for j,g in enumerate(G) if g[i]], dtype=int)
        src = np.array([ig[g[:i]+(g[i]-1,)+g[i+1:]] for g in (G[j] for j in dest)])
        heights = np.array([G[j][i] for j in dest])
        moves.append((src,dest))
        for h in range(1,m+1):
            keep = heights >= h
            A[dest[keep]] -= A[src[keep]]

    top = A[ig[(0,)*(r-1)+(m,)]]
    assert all(v*(2**q)*factorial(q) == H*factorial(m)*comb(d,p)
               for p,v in enumerate(top))
    print("LAYER", (r,d), "degree", m, "symmetric basis size", len(parts),
          "origin table (+,0,-)", tuple(int(np.count_nonzero(z))
          for z in (A>0,A==0,A<0)), "origin F_center",
          str(Fraction(A[0,-1],H)), flush=True)

    zero = (0,)*r
    stats = []
    for p in range(d//2+1):
        base = A[:,p]
        todo, certified = {zero}, []
        visited = depth = 0
        minimum = None
        while todo:
            nxt = set()
            for g in sorted(todo):
                if any(all(a<=b for a,b in zip(u,g)) for u in certified):
                    continue
                visited += 1
                depth = max(depth,sum(g))
                T = base.copy()
                for n,(src,dest) in zip(g,moves):
                    for _ in range(n):
                        T[src] += T[dest]
                value = T[0]
                minimum = value if minimum is None else min(minimum,value)
                if value < 0:
                    J = columns(g)
                    V = prod(b-a for a,b in combinations(J,2))
                    c = minor_layers(r,d,[J],False)[0][p]
                    assert H*c == V*value and c < 0
                    print("WITNESS I,J,(x,a,b) exponents,coefficient:",
                          tuple(range(r)),J,(D+sum(J)-d,d-p,p),c,flush=True)
                    return False
                if np.all(T>=0):
                    certified.append(g)
                else:
                    for i in range(r):
                        nxt.add(g[:i]+(g[i]+1,)+g[i+1:])
            todo = nxt
        stats.append((visited,len(certified),depth,minimum))
    print("CERTIFIED", (r,d), "splits",len(stats),"total visited/orthants/max depth",
          sum(s[0] for s in stats),sum(s[1] for s in stats),max(s[2] for s in stats),
          "global minima F_0,F_center",str(Fraction(stats[0][3],H)),
          str(Fraction(stats[-1][3],H)),flush=True)
    return True

for r,d in [(3,11),(4,13),(5,16),(6,20),(7,26)]:
    if not experiment(r,d):
        break
```
