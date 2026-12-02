```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt, comb
import sympy as sp

# Full 2-descent on y^2=x(x+A)(x+B), using the first two Kummer coordinates.
def insert(basis, x):
    while x:
        k = x.bit_length() - 1
        if k not in basis:
            basis[k] = x
            return
        x ^= basis[k]

@lru_cache(None)
def primes(n):
    return tuple(map(int, sp.factorint(n)))

@lru_cache(None)
def residues(p):
    return {i*i % p for i in range(1, p)}

@lru_cache(maxsize=250000)
def loc(z, p):
    assert z
    v = 0
    while z % p == 0:
        z //= p
        v ^= 1
    if p == 2:
        return v | {1:0, 3:6, 5:4, 7:2}[z % 8]
    return v | (2 if z % p not in residues(p) else 0)

def local_basis(A, B, p):
    w = 3 if p == 2 else 2
    basis = {}
    def sample(z, denominator):
        f = [z, z+A*denominator**2, z+B*denominator**2]
        if 0 in f:
            i = f.index(0)
            f[i] = f[(i+1)%3] * f[(i+2)%3]
        a,b,c = (loc(k,p) for k in f)
        if a ^ b ^ c == 0:
            insert(basis, a | (b << w))
    for z in (0,-A,-B):
        sample(z,1)
    # Finite-p local Kummer dimension is 2 for odd p and 3 for p=2.
    # Stop only upon attaining it; mere failure to find points is not a bound.
    for den in (1,p):
        for j in range(13):
            for root in (0,-A,-B):
                for u in ((1,3,5,7) if p == 2 else range(1,p)):
                    if len(basis) == w:
                        return tuple(basis.values())
                    sample(root*den**2 + u*p**j, den)
    assert len(basis) == w, (A,B,p,basis)
    return tuple(basis.values())

def rank_bound(A,B):
    S = primes(2*A*B*(B-A))
    generators = (-1,) + S
    m = len(generators)
    equations = {}
    insert(equations, 1 | (1 << m))  # equal real signs
    for p in S:
        w = 3 if p == 2 else 2
        image = local_basis(A,B,p)
        col = [loc(z,p) for z in generators]
        col += [z << w for z in col]
        for chi in range(1, 1 << (2*w)):
            if all((chi & b).bit_count()%2 == 0 for b in image):
                insert(equations, sum(((chi & c).bit_count()%2) << i
                                      for i,c in enumerate(col)))
    bound = 2*m - len(equations) - 2
    assert bound >= 0
    return bound

def sqrtq(n):
    n = F(n)
    if n < 0:
        return None
    a,b = isqrt(n.numerator),isqrt(n.denominator)
    return F(a,b) if a*a == n.numerator and b*b == n.denominator else None

Z = sp.symbols("Z")
def torsion(A,B):
    roots = (F(0),F(-A),F(-B))
    def halves(x):
        rr = [sqrtq(x-e) for e in roots]
        if None in rr:
            return set()
        return {x+a*b+b*c+c*a for a,b,c in product(*[(r,-r) for r in rr])}
    order4 = set().union(*(halves(x) for x in roots))
    order8 = set().union(*(halves(x) for x in order4))
    xs = set(roots) | order4 | order8
    f3 = sp.Poly(3*Z**4 + 4*(A+B)*Z**3 + 6*A*B*Z**2 - (A*B)**2,Z)
    for z in f3.ground_roots():
        x = F(int(z.p),int(z.q))
        if sqrtq(x*(x+A)*(x+B)) is None:
            continue
        xs.add(x)
        for i,e in enumerate(roots):
            xs.add(e+(e-roots[(i+1)%3])*(e-roots[(i+2)%3])/(x-e))
    # Mazur with full rational 2-torsion: C2 x C_{2n}, 1 <= n <= 4.
    size = 1 + sum(1 if x in roots else 2 for x in xs)
    assert size in (4,8,12,16)
    assert all(sqrtq(x*(x+A)*(x+B)) is not None for x in xs)
    return size, {x for x in xs if all(sqrtq(x-e) is not None for e in roots)}

def is_square(n):
    return n >= 0 and isqrt(n)**2 == n

@lru_cache(None)
def hits(a,q):
    return tuple(i for i in range(57) if is_square(a+i*q))

def windows(U,d,span):
    c = sqrtq(U)
    assert c is not None
    q = d*c.denominator**2
    for left in range(57-span):
        a = c.numerator**2 - left*q
        yield a,q

print("benchmark",hits(1,24),flush=True)
for d in (1,30,510):
    bounds, solved, sizes = Counter(), {}, Counter()
    for t in range(2,19):
        for h in range(1,t):
            b = rank_bound(d*h,d*t)
            bounds[b] += 1
            if b == 0:
                n,xs = torsion(d*h,d*t)
                sizes[n] += 1
                solved[h,t] = xs
    print("d",d,"rank-upper-bound histogram",sorted(bounds.items()),
          "rank-zero torsion orders",sorted(sizes.items()),flush=True)
    print("rank-zero bitmasks, t=2..18, bit h-1:",
          [sum(1<<(h-1) for h in range(1,t) if (h,t) in solved)
           for t in range(2,19)])
    triple_windows = {w for (h,t),xs in solved.items() for x in xs
                      for w in windows(x,d,t)}
    stats, block_windows, open_examples, anchors = Counter(),set(),[],set()
    for tail in combinations(range(1,19),4):
        I = (0,)+tail
        if I == (0,1,3,7,8):
            stats["logged five-block"] += 1
            continue
        if any(b-a == c-b == e-c for a,b,c,e in combinations(I,4)):
            stats["four in AP"] += 1
            continue
        projections = [ {x-d*r for x in solved[s-r,t-r]}
                        for r,s,t in combinations(I,3) if (s-r,t-r) in solved ]
        if not projections:
            stats["no finite projection"] += 1
            if len(open_examples)<6:
                open_examples.append(I)
            continue
        common = set.intersection(*projections)
        valid = {u for u in common if all(sqrtq(u+d*i) is not None for i in I)}
        if not valid:
            stats["exhausted, impossible"] += 1
            continue
        stats["exhausted, realized"] += 1
        stats["realized block-anchor pairs"] += len(valid)
        for u in valid:
            anchors.add(u)
            block_windows.update(windows(u,d,I[-1]))
    assert sum(v for k,v in stats.items() if k != "realized block-anchor pairs") == comb(18,4)
    print("block counts",dict(stats),"open examples",open_examples)
    print("realized block anchors U",sorted(map(str,anchors)))
    for label,ws in (("block",block_windows),("triple",triple_windows)):
        if ws:
            a,q = min(ws,key=lambda w:(-len(hits(*w)),w[1],w[0]))
            print(label,"distinct windows",len(ws),"best (count,a,q,indices)",
                  (len(hits(a,q)),a,q,hits(a,q)))
            print(label,"wins",[(a,q,hits(a,q)) for a,q in sorted(ws) if len(hits(a,q))>=13][:5])
        else:
            print(label,"distinct windows 0")
    print(flush=True)
```
