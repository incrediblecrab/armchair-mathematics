```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from sympy import factorint
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Full 2-descent: P -> ([X],[X+A]) on V^2=X(X+A)(X+B).
# Outside primes dividing 2AB(B-A), both valuations are even:
# at a denominator all three valuations coincide, and at an integral
# X at most one factor can have positive valuation.
def binary_rank(rows):
    piv = {}
    for h in rows:
        while h:
            k = h.bit_length()-1
            if k not in piv:
                piv[k] = h
                break
            h ^= piv[k]
    return len(piv)

@lru_cache(None)
def rank_upper(A, B):
    primes = tuple(sorted(map(int, factorint(2*A*B*(B-A)))))
    generators = (-1,) + primes
    m = len(generators)
    # At the real place X and X+A have the same squareclass.
    equations = [1 | (1 << m)]
    for p in primes:
        w = 3 if p == 2 else 2
        expected = 8 if p == 2 else 4  # |E(Q_p)/2E(Q_p)| with full E[2]

        def valuation(n):
            assert n
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            return e

        def local_class(n):
            assert n
            e = valuation(n)
            u = n // p**e
            if p == 2:
                return (e & 1) | (int(u % 4 == 3) << 1) | (int(u % 8 in (3,5)) << 2)
            return (e & 1) | (int(pow(u % p, (p-1)//2, p) != 1) << 1)

        image = {0}

        def sample(n, L=1):
            # X=n/L, L a square. At a root use the derivative squareclass.
            fs = (n, n+L*A, n+L*B)
            cs = [local_class(f) if f else 0 for f in fs]
            if 0 in fs:
                z = fs.index(0)
                cs[z] = cs[(z+1)%3] ^ cs[(z+2)%3]
            if cs[0] ^ cs[1] ^ cs[2]:
                return
            h = cs[0] | (cs[1] << w)
            if h not in image:
                image.update([v ^ h for v in image])

        centers = (0, -A, -B)
        for r in centers:
            sample(r)
        if p == 2:
            for n in (1,3,5,7):
                sample(n, 4)
        units = (1,3,5,7) if p == 2 else range(1,p)
        depth = max(valuation(d) for d in (A,B,B-A)) + 6
        for t in range(depth):
            if len(image) == expected:
                break
            for r in centers:
                for u in units:
                    sample(r + p**t*u)
        # Never use an incomplete local image as an upper-bound condition.
        assert len(image) == expected, (A,B,p,len(image),expected)

        cols = [local_class(g) for g in generators]
        cols += [h << w for h in cols]
        for h in range(1, 1 << (2*w)):
            if all((h & v).bit_count() % 2 == 0 for v in image):
                equations.append(sum(((h & v).bit_count() % 2) << j
                                     for j,v in enumerate(cols)))
    # E(Q)/2E(Q) injects, and its dimension is rank + 2.
    bound = 2*m - binary_rank(equations) - 2
    assert bound >= 0
    return bound

def normalized(A,B):
    g = gcd(A,B)
    u = next(z for z in range(isqrt(g),0,-1) if g%(z*z)==0)
    return A//(u*u), B//(u*u)

bounds = Counter()
models = {}
zero_shapes = set()
for i,j,k in combinations(range(1,57),3):
    A,B = i*(k-j),j*(k-i)
    n,c = (i+j-k)**2,A*B
    # All shapes not passing this filter already have a nontorsion point.
    if n and n*n != 16*c and 3*n**4+16*(A+B)*n**3+96*c*n*n-256*c*c:
        continue
    E = normalized(A,B)
    b = rank_upper(*E)
    models[E] = b
    bounds[b] += 1
    if b == 0:
        zero_shapes.add((i,j,k))

assert sum(bounds.values()) == 792 and len(models) == 489
print("rank upper bound -> anchored shapes:", sorted(bounds.items()))
print("rank upper bound -> distinct models:", sorted(Counter(models.values()).items()))
print("certified rank-zero shapes:", len(zero_shapes),
      "first examples:", sorted(zero_shapes)[:10], flush=True)

S = (0,5,14,16,17,18,24,27,28,35,43,47,50)
for s,b,c,e in combinations(S,4):
    assert (b-s,c-s,e-s) not in zero_shapes
clauses = [[-(s+1),-(s+i+1),-(s+j+1),-(s+k+1)]
           for i,j,k in sorted(zero_shapes) for s in range(57-k)]
print("certified rank-zero placements:", len(clauses))
enc = CardEnc.atleast(lits=list(range(1,58)), bound=13, top_id=57,
                      encoding=EncType.cardnetwrk)
with Glucose4(bootstrap_with=clauses + enc.clauses) as solver:
    assert solver.solve(assumptions=[n+1 if n in S else -(n+1) for n in range(57)])
print("rank-zero-only Boolean search: SAT; independently positive-rank witness:", S)
```
