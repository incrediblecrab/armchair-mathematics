```python
from fractions import Fraction
from functools import cache
from itertools import accumulate, combinations, permutations
from math import comb, lcm, prod

def simplex(dim, budget):
    if dim == 0:
        yield ()
    else:
        for j in range(budget + 1):
            for tail in simplex(dim - 1, budget - j):
                yield (j,) + tail

def vand(X):
    return prod(y - x for x, y in combinations(X, 2))

def run(r, k):
    d = comb(r, 2) + k
    dim, cap, np = 2*r - 1, 2*k, d//2 + 1
    grid = list(simplex(dim, cap))
    nmax = 2*(r-1) + cap
    Smax = r*(r-1) + r*cap
    # In a single permutation product, every coefficient is at most
    # its value at a=b=1, which is at most (1+nmax)^Smax.
    w = ((1+nmax)**Smax).bit_length()
    B, mask = 1 << w, (1 << w) - 1

    # entry[n][m] = [z^m] P_n(1; B*z,z), including P_0=1.
    entry = []
    for n in range(nmax+1):
        a = [1] + [0]*d
        for h in range(1, n):
            f = h*B + n-h
            for m in range(min(d, h), 0, -1):
                a[m] += f*a[m-1]
        entry.append(a[:min(d, max(0, n-1))+1])

    @cache
    def prefix(ns):
        if not ns:
            return (1,) + (0,)*d
        left, right = prefix(ns[:-1]), entry[ns[-1]]
        return tuple(sum(right[j]*left[m-j]
                         for j in range(min(m+1, len(right))))
                     for m in range(d+1))

    @cache
    def term(ns):
        left, right = prefix(ns[:-1]), entry[ns[-1]]
        z = sum(c*left[d-j] for j, c in enumerate(right))
        # Decode before taking the signed determinant sum.
        return tuple((z >> (w*p)) & mask for p in range(np))

    perms = [(perm, (-1)**sum(x > y for x, y in combinations(perm, 2)))
             for perm in permutations(range(r))]

    def indices(u):
        I = tuple(accumulate((1+g for g in u[1:r]), initial=0))
        J = tuple(accumulate((1+g for g in u[r:]), initial=u[0]))
        return I, J

    raw = {}
    den = {}
    for u in grid:
        I, J = indices(u)
        F = [0]*np
        for perm, sign in perms:
            ns = tuple(sorted(I[i] + J[perm[i]] for i in range(r)))
            for p, v in enumerate(term(ns)):
                F[p] += sign*v
        raw[u] = tuple(F)
        den[u] = vand(I)*vand(J)

    L = lcm(*set(den.values()))
    C = {u: tuple(f*(L//den[u]) for f in raw[u]) for u in grid}
    for j in range(dim):
        old = C
        C = old.copy()
        for u in grid:
            h = u[j]
            if h:
                line = [old[u[:j]+(t,)+u[j+1:]] for t in range(h+1)]
                weights = [(-1)**(h-t)*comb(h,t) for t in range(h+1)]
                C[u] = tuple(sum(wt*v for wt,v in zip(weights,col))
                             for col in zip(*line))

    print(f"r={r} k={k} d={d} p=0..{np-1} simplex={len(grid)}", flush=True)
    print("origin F:", raw[(0,)*dim])
    for h in range(cap+1):
        vals = [v for u in grid if sum(u)==h for v in C[u]]
        print("order", h, "(-,0,+)", (sum(v<0 for v in vals),
              vals.count(0), sum(v>0 for v in vals)),
              "min", str(Fraction(min(vals),L)), "max", str(Fraction(max(vals),L)))
    v,u,p = min((v,u,p) for u in grid for p,v in enumerate(C[u]))
    print("minimum Newton coefficient:", str(Fraction(v,L)), "alpha",u,"p",p)
    v,u,p = min((v,u,p) for u in grid for p,v in enumerate(raw[u]))
    print("minimum direct F:",v,"I,J",indices(u),"p",p, flush=True)
    if any(v<0 for row in C.values() for v in row):
        for p in range(np):
            bad = [u for u in grid if C[u][p]<0]
            if bad:
                u = min(bad,key=lambda u:(sum(u),u))
                print("first negative difference for p",p,"alpha",u,
                      "value",str(Fraction(C[u][p],L)),"F(alpha)",raw[u][p])
    prefix.cache_clear()
    term.cache_clear()

for r,k in [(4,1),(4,2),(4,3),(5,1),(5,2)]:
    run(r,k)
```
