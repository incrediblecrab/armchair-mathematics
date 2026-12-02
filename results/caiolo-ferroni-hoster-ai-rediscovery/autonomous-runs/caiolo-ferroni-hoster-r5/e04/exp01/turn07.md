```python
# Verify one common separator triple for both seed families, including
# unvisited paths. Use integer bounds per basis, with no arbitrary scaling.
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import factorial, prod

cuts = ((-2, 3, -1), (-1, 8, 1), (-1, 64, -1))

@lru_cache(None)
def transform(r):
    W = defaultdict(lambda: [0]*5)
    for S in range(1 << (r-2)):
        if S & (S << 1):
            continue
        T = S
        while True:
            W[T][S.bit_count()] += (-1)**(S.bit_count()-T.bit_count())
            if T == 0:
                break
            T = (T-1) & S
    terms = []
    for T, w in W.items():
        cuts_at = [0] + [i+1 for i in range(r-2) if T >> i & 1] + [r]
        terms.append((tuple(zip(cuts_at, cuts_at[1:])),
                      tuple((i,c) for i,c in enumerate(w) if c)))
    return terms

@lru_cache(None)
def basis_weight(b):
    # For a descending run of block minima on [i,j), the probability
    # is prod(b[h]/sum(b[i:h+1])). Dividing out the prod(b) ordered
    # bases per flag leaves just reciprocal running sums. Disjoint
    # runs have independent relative orders.
    r, n = len(b), sum(b)
    D = {}
    for i in range(r):
        total, den = 0, 1
        for j in range(i+1, r+1):
            total += b[j-1]
            den *= total
            D[i,j] = den
    A = [0]*5
    for runs, terms in transform(r):
        q, rem = divmod(factorial(n), prod(D[z] for z in runs))
        assert not rem
        for i,c in terms:
            A[i] += c*q
    assert min(A) > 0
    return tuple(A)

def seed_check(s):
    # In each summand one point is outside the chosen basis; it enters
    # when the last basis point of that summand enters.
    r, n = 6+s, 9+s
    total = [0]*5
    positions = set(range(r))
    for p in combinations(range(r),3):
        for q in combinations(sorted(positions-set(p)),3):
            last = {max(p),max(q),max(positions-set(p)-set(q))}
            A = basis_weight(tuple(1+int(i in last) for i in range(r)))
            for j in range(5):
                total[j] += A[j]
    mult = 16*(s+1)*factorial(3)**2*factorial(s)
    result = [divmod(mult*v,factorial(n)) for v in total]
    assert all(rem==0 for val,rem in result)
    return tuple(val for val,rem in result)

def bound(r,m0):
    n = r+m0
    def leaf(b):
        A = basis_weight(b)
        return tuple((factorial(r)*sign*sum(v*a**j*q**(4-j)
                     for j,v in enumerate(A)))//factorial(n)
                     for a,q,sign in cuts)
    def visit(k,m,suffix):
        if not m:
            return leaf((1,)*k+suffix)
        if k == 2:
            return leaf((1,1+m)+suffix)
        # When removing a uniform remaining vertex, J is its incidence
        # count in remaining fundamental supports. Each support has >=2
        # vertices. At the root each vertex is incident (no coloops).
        vals = {j:visit(k-1,m-j,(1+j,)+suffix)
                for j in range(int(k==r),m+1)}
        opts = [v for j,v in vals.items() if k*j >= 2*m]
        for j,v in vals.items():
            for h,w in vals.items():
                if k*j < 2*m < k*h:
                    u,z = k*h-2*m, 2*m-k*j
                    opts.append(tuple((u*x+z*y)//(u+z) for x,y in zip(v,w)))
        return tuple(map(min,zip(*opts)))
    return visit(r,m0,())

expected = {3:(27,7595,136315,334157,66850),
            4:(36,20606,638529,2992576,1989653)}
for s in (3,4):
    assert seed_check(s) == expected[s]
    print("basis-weight reconstruction of seed",s,expected[s],flush=True)
    rows = []
    for depth in range(5):
        row = bound(6+s,3+depth)
        print("rank/depth",6+s,depth,
              "integer lower bounds for sign*q^4*G(a/q)/number_of_bases",
              row,flush=True)
        rows.append(row)
    print("rank",6+s,"common cuts",cuts,"minima over all depths",
          tuple(map(min,zip(*rows))),"all positive",
          all(min(row)>0 for row in rows),flush=True)
```
