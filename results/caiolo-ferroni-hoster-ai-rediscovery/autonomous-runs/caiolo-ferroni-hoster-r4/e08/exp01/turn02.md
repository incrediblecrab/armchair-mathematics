```python
from itertools import combinations, product
from collections import Counter
from array import array
from math import comb, prod
import sympy as sp

def interval_inversion(m, k):
    r, n = len(m), sum(m)
    N = 1 << n
    E = N - 1
    starts = [sum(m[:i]) for i in range(r)]
    legs = [((1 << a)-1) << b for a,b in zip(m,starts)]
    forbidden = set()
    for a in product(*(range(v) for v in m)):
        if len(forbidden) == k:
            break
        if sum(a) % max(m) == 0:
            forbidden.add(sum(1 << (j+b) for j,b in zip(a,starts)))
    assert len(forbidden) == k

    # Start from actual labeled bases, without using the proposed flat list.
    # An r-subset spans in the vector representation precisely when it meets
    # r legs, or meets r-1 legs (one double supplies the u direction).
    independent = bytearray(N)
    for I in combinations(range(n),r):
        S = sum(1 << i for i in I)
        if S not in forbidden and sum(bool(S & L) for L in legs) >= r-1:
            independent[S] = 1
    nbases = sum(independent)
    for S in range(E,0,-1):
        if independent[S]:
            bits = S
            while bits:
                b = bits & -bits
                independent[S ^ b] = 1
                bits ^= b

    rank = bytearray(N)
    for S in range(1,N):
        if independent[S]:
            rank[S] = S.bit_count()
        else:
            bits, best = S, 0
            while bits and best < r:
                b = bits & -bits
                best = max(best,rank[S ^ b])
                bits ^= b
            rank[S] = best

    # Flats are determined by single-element extensions. Group two flats
    # only if rank and all strict-subflat type counts are identical.
    typ = array('i',[-1])*N
    types, ranks, rows = {}, [], []
    nflat = 0
    for S in range(N):
        s = rank[S]
        if s == r and S != E:
            continue
        outside = E ^ S
        while outside:
            b = outside & -outside
            if rank[S | b] == s:
                break
            outside ^= b
        if outside:
            continue
        nflat += 1
        counts = Counter()
        if S:
            counts[0] = 1
            F = (S-1) & S
            while F:
                if typ[F] >= 0:
                    counts[typ[F]] += 1
                F = (F-1) & S
        sig = (s,tuple(sorted(counts.items())))
        if sig not in types:
            u = types[sig] = len(rows)
            ranks.append(s)
            counts[u] = 1
            rows.append(dict(counts))
        typ[S] = types[sig]
    assert typ[E] == len(rows)-1 and typ[0] == 0

    # Rows are upper flats and columns lower types. Z is aggregated zeta;
    # M=Z^{-1} is aggregated Mobius. For upper u, lower l, the aggregated
    # reversed characteristic entry is sum_h Z[u,h] M[h,l] x^(rk(h)-rk(l)).
    mob, H = [], []
    for u,Z in enumerate(rows):
        M = Counter({u:1})
        for h,z in Z.items():
            if h != u:
                for l,v in mob[h].items():
                    M[l] -= z*v
        mob.append(dict(M))
        if u == 0:
            H.append([1])
            continue
        ans = [0]*ranks[u]
        for l in Z:
            if l == u:
                continue
            g = ranks[u]-ranks[l]
            raw = [0]*(g+1)
            for h,z in Z.items():
                v = mob[h].get(l,0)
                if v:
                    raw[ranks[h]-ranks[l]] += (-1)**g*z*v
            assert sum(raw) == 0
            # Synthetic division by x-1, then H = -(bar kernel)^(-1).
            coeff = 0
            for i in range(g):
                coeff -= raw[i]
                for j,v in enumerate(H[l]):
                    ans[i+j] += coeff*v
            assert coeff == raw[g]
        H.append(ans)

    h = H[-1]
    d = (r-1)//2
    gamma = []
    for i in range(d+1):
        gamma.append(h[i]-sum(gamma[j]*comb(r-1-2*j,i-j) for j in range(i)))
    assert all(v == sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(gamma)
                        if 0 <= i-j <= r-1-2*j) for i,v in enumerate(h))
    return nbases,nflat,len(rows),tuple(h),tuple(gamma)

x = sp.Symbol("x")
def sturm_ends(coefs):
    f = sp.Poly.from_list(list(reversed(coefs)),x,domain=sp.QQ)
    sf = f.sqf_part()
    seq = sf.sturm()
    def V(s):
        s = [v for v in s if v]
        return sum(a != b for a,b in zip(s,s[1:]))
    return (sf.degree(),
            V([sp.sign(p.LC())*(-1)**p.degree() for p in seq]),
            V([sp.sign(p.TC()) for p in seq]))

def eulerian(r):
    a = [1]
    for n in range(2,r+1):
        a = [(j+1)*(a[j] if j<len(a) else 0)
             +(n-j)*(a[j-1] if j else 0) for j in range(n)]
    return tuple(a)

for m,klist in [((2,)*9,(0,137,256)),
                ((2,)*7+(3,3),(0,173,384))]:
    base = None
    for k in klist:
        nb,nf,nt,h,g = interval_inversion(m,k)
        if base is None:
            base = h
        assert h == tuple(a-k*b for a,b in zip(base,eulerian(len(m))))
        print("m,k,K,bases,flats,types:",m,k,prod(m)//max(m),nb,nf,nt)
        print("G ascending:",g,"direct H Sturm (sfdeg,V-,V0):",sturm_ends(h))
        if k == 173:
            print("interior H ascending:",h)
        print(flush=True)
```
