```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from collections import Counter
from math import comb

# A common core C and petals C + V_h, where all displayed summands
# C,V_1,...,V_b are independent coordinate spaces over F_q.
# In each petal, choose whole projective cells by the last nonzero
# coordinate in V_h; all core coordinates are free. Independently
# choose cells inside C. Then optionally truncate the resulting matroid.
def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n+1):
        for tail in partitions(n-k, k):
            yield (k,) + tail

def pivot_exp(i, j):
    return sum(((j ^ i) & ((1 << a)-1)).bit_count()
               for a in range(j.bit_length()) if i >> a & 1)

class Petals:
    def __init__(self, c, dims):
        self.c, self.dims = c, dims
        n = self.n = c + sum(dims)
        self.top = (1 << n)-1
        self.core = (1 << c)-1
        blocks = [self.core]
        offset = c
        for d in dims:
            blocks.append(((1 << d)-1) << offset)
            offset += d
        self.blocks = blocks
        self.size = [i.bit_count() for i in range(1 << n)]
        self.req, self.down = [], []
        for j in range(1 << n):
            # A spanned subspace is the sum of its intersections with
            # the petals. If any projection is nonzero and spanned,
            # its highest selected cell also spans the core intersection.
            last = lambda v: 1 << (v.bit_length()-1) if v else 0
            req = sum(last(j & b) for b in blocks[1:])
            self.req.append(req or last(j & self.core))
            row = []
            i = j
            while i:
                i = (i-1) & j
                e = sum(pivot_exp(i & b, j & b) for b in blocks)
                # Independent lifts of the projected subspaces into
                # (core of upper flat)/(core of lower flat).
                e += ((j ^ i) & self.core).bit_count() * (i & ~self.core).bit_count()
                row.append((i,e))
            self.down.append(row)

    def lattice(self, selection, r):
        T = self.top
        assert self.req[T] & selection == self.req[T]
        active = [j for j in range(T)
                  if self.size[j] < r and self.req[j] & selection == self.req[j]] + [T]
        ix = {j:k for k,j in enumerate(active)}
        down = [[(ix[i],e) for i,e in self.down[j] if i in ix] for j in active]
        rank = [self.size[j] for j in active[:-1]] + [r]
        return rank, down

def compute(lattice, q, check=False):
    rank, exp = lattice
    r, n = rank[-1], len(rank)
    powers = [q**i for i in range(1+max(e for row in exp for _,e in row))]
    down = [[(i,powers[e]) for i,e in row] for row in exp]
    lo = [1]
    for row in down[1:]:
        lo.append(-sum(t*lo[i] for i,t in row))
    # hi[k] aggregates mu(F,top) over all F of type k. This backward
    # recurrence uses only LOWER containment multiplicities.
    hi = [0]*n
    hi[-1] = 1
    for j in reversed(range(n)):
        for i,t in down[j]:
            hi[i] -= t*hi[j]
    assert hi[0] == lo[-1]
    N = abs(hi[0])
    A = {a:sum(abs(l*h) for k,l,h in zip(rank,lo,hi) if k == a)
         for a in range(1,r-1)}
    B = {}
    for a in range(1,r-3):
        v = [0]*n
        for j,k in enumerate(rank):
            if k == a:
                v[j] = abs(lo[j])
            elif a < k < r-1:
                v[j] = -sum(t*v[i] for i,t in down[j])
        for b in range(a+2,r-1):
            B[a,b] = sum(abs(v[j]*hi[j]) for j,k in enumerate(rank) if k == b)
    sl = {(a,b):A[a]*A[b]-N*z for (a,b),z in B.items()}
    g1 = sum(A.values())-(r-2)*N
    g2 = sum(z-A[a]-A[b]+N for (a,b),z in B.items())
    D = g1*g1-4*N*g2
    assert min(N,g1,g2) > 0
    if check or D < 0:
        # Calculate the bottom row of Q^{-1}, then multiply by Z.
        f = [[1]+[0]*r]
        for j,row in enumerate(down[1:],1):
            out = [0]*(r+1)
            for i,t in row:
                d = rank[j]-rank[i]
                mult = -(-1)**d*t
                for a in range(rank[i]+1):
                    for b in range(d+1):
                        out[a+b] += mult*f[i][a]
            f.append(out)
        h = f[-1][:]
        for i,t in down[-1]:
            d = r-rank[i]
            for a in range(rank[i]+1):
                h[a+d] += (-1)**d*t*f[i][a]
        assert h == [sum(z*comb(r-1-2*k,j-k) for k,z in enumerate((N,g1,g2))
                         if 0 <= j-k <= r-1-2*k) for j in range(r+1)]
        return N,A,B,sl,(N,g1,g2),D,h[:-1]
    return N,A,B,sl,(N,g1,g2),D,None

qs = (2, 7, 101)
best, neg, counts = {}, {}, Counter()
for n in (5,6,7):
    for c in range(n+1):
        for dims in partitions(n-c):
            P = Petals(c,dims)
            for selection in range(1 << n):
                if P.req[P.top] & selection != P.req[P.top]:
                    continue
                # Quotient out permutations of equal-dimensional petals.
                codes = [((selection & b) // (b & -b)) for b in P.blocks[1:]]
                if any(d == e and a > b for d,e,a,b in
                       zip(dims,dims[1:],codes,codes[1:])):
                    continue
                for r in (5,6):
                    if r > n:
                        continue
                    L = P.lattice(selection,r)
                    for q in qs:
                        N,A,B,sl,g,D,h = compute(L,q)
                        counts[n,r,"examples"] += 1
                        if D < 0:
                            print("CONJECTURE COUNTEREXAMPLE n,r,c,dims,selection,q",
                                  (n,r,c,dims,selection,q),N,A,B,sl,g,D,h,flush=True)
                            raise SystemExit
                        for pair,s in sl.items():
                            a,b = pair
                            counts[n,r,"negative slacks"] += s < 0
                            counts[n,r,"zero slacks"] += s == 0
                            desc = (n,r,c,dims,selection,q)
                            entry = (Fraction(s,A[a]*A[b]),desc)
                            key = (n,r,pair,q)
                            if key not in best or entry < best[key]:
                                best[key] = entry
                            if s < 0 and (r,pair) not in neg:
                                neg[r,pair] = desc
                                print("PAIR FAILURE",pair,desc,compute(L,q,True),flush=True)
    print("ambient rank",n,"counts",
          sorted((k,v) for k,v in counts.items() if k[0] == n),flush=True)
    for k in sorted(best):
        if k[0] == n and k[-1] == qs[-1]:
            print("minimum relative slack; (n,r,pair,q), (ratio,(n,r,c,dims,cell mask,q))",
                  k,best[k],flush=True)

print("first pair failures",neg)
for r in (5,6):
    pair = (1,r-2)
    _,desc = min(v for k,v in best.items() if k[1:3] == (r,pair))
    n,_,c,dims,selection,q = desc
    P = Petals(c,dims)
    print("closest checkpoint",pair,desc,compute(P.lattice(selection,r),q,True),flush=True)
```
