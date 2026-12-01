```python
from itertools import product, combinations, combinations_with_replacement
from math import comb, prod
from fractions import Fraction
from collections import Counter, defaultdict

def lattice(n, k):
    r = len(n) + k
    # (rank, 0) groups unsaturated flats: every lower interval is Boolean.
    # A nonzero mask denotes the unique saturated union of those blocks.
    states = [(j, 0) for j in range(r)]
    for m in range(1, 1 << len(n)):
        if sum(n[i]-1 for i in range(len(n)) if m >> i & 1) >= k:
            states.append((m.bit_count()+k, m))
    states.sort()
    idx = {s:i for i,s in enumerate(states)}
    ranks = [h for h,m in states]
    Z = []
    for i,(h,m) in enumerate(states):
        if not m:
            row = {idx[j,0]:comb(h,j) for j in range(h+1)}
        else:
            row = {j:1 for j,(_,u) in enumerate(states) if u and (u & m) == u}
            caps = [v if m >> j & 1 else 0 for j,v in enumerate(n)]
            bins = [[comb(v,a) for a in range(min(v,k)+1)] for v in caps]
            for u in product(*(range(len(b)) for b in bins)):
                t = sum(u)
                if t - sum(a != 0 for a in u) < k:
                    j = idx[t,0]
                    row[j] = row.get(j,0) + prod(b[a] for b,a in zip(bins,u))
        assert row[i] == 1 and all(ranks[j] < h for j in row if j != i)
        Z.append(row)
    assert states[-1] == (r, (1 << len(n))-1) and len(Z[-1]) == len(states)
    return ranks, Z

def flag_gamma(R, Z):
    flags = []
    for i,h in enumerate(R):
        f = [0] * (1 << max(0,h-1))
        f[0] = 1
        for j,z in Z[i].items():
            if j == 0 or j == i:
                continue
            bit = 1 << (R[j]-1)
            for t,v in enumerate(flags[j]):
                f[bit | t] += z*v
        flags.append(f)
    d = R[-1]-1
    beta = flags[-1][:]
    for j in range(d):
        bit = 1 << j
        for t in range(1 << d):
            if t & bit:
                beta[t] -= beta[t ^ bit]
    g = [0]*(d//2+1)
    for s in range(1 << (d-1)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[((1 << d)-1) ^ s]
    return g

def kernel_chow(R, Z):
    # Rows are upper flats. M = Z^{-1}, and C^rev = Z M^rev.
    M, H = [], []
    for i,h in enumerate(R):
        mi = {i:1}
        for w,z in Z[i].items():
            if w != i:
                for u,v in M[w].items():
                    mi[u] = mi.get(u,0) - z*v
        M.append({u:v for u,v in mi.items() if v})
        if i == 0:
            H.append([1])
            continue
        C = {}
        for w,z in Z[i].items():
            for u,v in M[w].items():
                if u != i:
                    if u not in C:
                        C[u] = [0]*(h-R[u]+1)
                    C[u][R[w]-R[u]] += z*v
        hi = [0]*h
        for u,p in C.items():
            assert sum(p) == 0
            e = h-R[u]
            sign = (-1)**e
            b = 0
            for j in range(e-1,-1,-1):
                b += p[j+1]  # coefficient j after division by x-1
                for l,v in enumerate(H[u]):
                    hi[j+l] += sign*b*v
        H.append(hi)
    return H[-1]

def det(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1)**j * v * det([row[:j]+row[j+1:] for row in A[1:]])
               for j,v in enumerate(A[0]))

def hermite_minors(g):
    m, a = len(g)-1, g[-1]
    # Monic polynomial of y=a*t. This scales principal minor I by a^(2 sum I).
    c = [1] + [g[m-i]*a**(i-1) for i in range(1,m+1)]
    s = [m]
    for j in range(1,2*m-1):
        s.append(-sum(c[i]*s[j-i] for i in range(1,min(j-1,m)+1))
                 - (j*c[j] if j <= m else 0))
    for l in range(1,m+1):
        for I in combinations(range(m),l):
            v = det([[s[i+j] for j in I] for i in I])
            yield I, Fraction(v, a**(2*sum(I)))

def ev(g, t):
    p,q = t.numerator,t.denominator
    return sum(v*p**j*q**(len(g)-1-j) for j,v in enumerate(g))

def separators(gs):
    m = len(gs[0])-1
    probes = sorted({Fraction(-p,q) for p in range(1,65) for q in range(1,65)})
    best = [(0,())] + [None]*(m-1)
    for t in probes:
        vals = [ev(g,t) for g in gs]
        sign = 1 if min(vals)>0 else -1 if max(vals)<0 else 0
        for j in range(m-1,0,-1):
            if best[j-1] is not None and sign == (-1)**(m-j):
                cost, prev = best[j-1]
                cand = (cost+abs(t.numerator)+t.denominator, prev+(t,))
                if best[j] is None or cand < best[j]:
                    best[j] = cand
    if best[-1] is None:
        return None
    return [(str(t), min((-1)**(m-j)*ev(g,t) for g in gs))
            for j,t in enumerate(best[-1][1],1)]

grid = (2,4,16,256,65536)
groups = defaultdict(list)
stats = defaultdict(Counter)
verified = 0
witness = None
for k in (2,3,4):
    for abc in combinations_with_replacement(grid,3):
        n = (2,3)+abc
        R,Z = lattice(n,k)
        g = flag_gamma(R,Z)
        d = R[-1]-1
        H = kernel_chow(R,Z)
        expanded = [sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)
                        if 0 <= i-j <= d-2*j) for i in range(d+1)]
        assert H == expanded, (n,k,H,expanded)
        verified += 1
        while len(g)>1 and g[-1] == 0:
            g.pop()
        assert g[0]>0 and min(g)>=0
        key = (k,len(g)-1)
        groups[key].append(g)
        for I,v in hermite_minors(g):
            stats[key][(v>0)-(v<0)] += 1
            if v<0 and witness is None:
                witness = (n,k,g,H,I,v)
        if abc == (2,2,2):
            print("smallest triple: k, G ascending, H* ascending:", k,g,H)
print("flag/kernel polynomial agreements:", verified)
for key,gs in sorted(groups.items()):
    print("(k,deg G), cases, minors (+,0,-):", key,len(gs),
          tuple(stats[key][i] for i in (1,0,-1)))
    print("minimum constant and leading coefficients:",min(g[0] for g in gs),
          min(g[-1] for g in gs))
    print("common interior probes, minimum sign-adjusted denominator-cleared values:",
          separators(gs))
if witness is not None:
    import sympy as sp
    n,k,g,H,I,v = witness
    x = sp.symbols("x")
    F = sp.Poly.from_list(H[::-1],x).sqf_part()
    print("WITNESS: blocks, k, G, H*, zero-based minor indices, exact minor:",
          n,k,g,H,I,v)
    print("square-free H*: degree, number of real roots:",
          F.degree(), F.count_roots(-sp.oo,sp.oo))
else:
    print("No negative principal Hermite minor on the grid.")
```
