```python
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import cache
from math import lcm, prod
import sympy as sp

# Extend the longer-chain pole obstruction to arbitrarily large B.
# For a<b the pole order index is r=2a+3b. Equality requires Phi_r | N_A.
# For a=b, Phi_(5a) | N_A-N_B is necessary, independently of rooting.
limit, x = 19, 16
q = sp.symbols("q")
@cache
def cyclovalue(r):
    return int(sp.Poly(sp.cyclotomic_poly(r, q), q).eval(x))

D = [1]
for j in range(1, limit+1):
    D.append(D[-1]*(1-x**j))
M = lcm(*(x**j-1 for j in range(1, limit+1)))
W = [0] + [M//(1-x**j) for j in range(1, limit+1)]
sizes, children, factors = [], [], []

def childsets(rem, cap, first=0):
    if not rem:
        yield ()
        return
    for i in range(first, bisect_right(sizes, min(cap, rem))):
        for rest in childsets(rem-sizes[i], cap, i):
            yield (i,) + rest

def convolution(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i+j] += u*v
    return out

@cache
def small_forest(ids):
    if not ids:
        return [1], 1
    h, d = small_forest(ids[:-1])
    i = ids[-1]
    return convolution(h, factors[i]), d*D[sizes[i]]

def eval_tree(ids, n, need_factor=False):
    # factors[i] = D_s * (S_i - B_i(z)). Multiply branches, then shift by z.
    end = len(ids)
    weight = n-1
    while weight > 9:
        end -= 1
        weight -= sizes[ids[end]]
    h, den = small_forest(ids[:end])
    for i in ids[end:]:
        h, den = convolution(h, factors[i]), den*D[sizes[i]]
    scale, residue = divmod(D[n], den)
    assert not residue and len(h) == n
    value, residue = divmod(scale*sum(u*v for u,v in zip(h, W[1:])), M)
    assert not residue
    if need_factor:
        return [value] + [-scale*u for u in h]
    return value

by_size = {}
for n in range(1, limit//2+1):
    start = len(sizes)
    for ids in list(childsets(n-1, n-1)):
        f = eval_tree(ids, n, True)
        sizes.append(n)
        children.append(ids)
        factors.append(f)
    by_size[n] = range(start, len(sizes))

def free(n):
    yield from childsets(n-1, (n-1)//2)
    if n % 2 == 0:
        halves = by_size[n//2]
        for i in halves:
            for j in range(i, halves.stop):
                yield children[i]+(j,)

def decode(ids):
    return tuple(decode(children[i]) for i in ids)

# Independent path formula checks the integer scaling and signs.
paths = [Fraction(1)]
path_id = {}
for n in range(1,limit+1):
    paths.append(sum((-1)**(j-1)*paths[n-j]/(1-x**j) for j in range(1,n+1)))
    if n in by_size:
        kids = () if n == 1 else (path_id[n-1],)
        path_id[n] = next(i for i in by_size[n] if children[i] == kids)
    kids = tuple(path_id[s] for s in ((n-1)//2, n//2) if s)
    assert eval_tree(kids, n) == D[n]*paths[n]

expected = [0,1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741,
            19320,48629,123867,317955]
phi = sp.sieve.totientrange
# deg N_A <= d=a(a-1)/2. Since d<=171<480, r with phi(r)<=d
# has at most four distinct prime factors, so r/phi(r)<=210/48.
upper = 210*(limit*(limit-1)//2)//48
tot = [0] + list(map(int, phi(1, upper+1)))
unequal_hits, equal_hits = [], []
all_checks = 0
for a in range(2,limit+1):
    d = a*(a-1)//2
    orders = [(r,cyclovalue(r)) for r in range(5*a+3, 210*d//48+1, 3)
              if tot[r] <= d]
    equal_mod = cyclovalue(5*a)
    seen, equal_sources = Counter(), {}
    count = uh = eh = 0
    for ids in free(a):
        v = eval_tree(ids, a)
        count += 1
        for r, mo in orders:
            if v % mo == 0:
                uh += 1
                if len(unequal_hits) < 15:
                    unequal_hits.append((a,(r-2*a)//3,decode(ids)))
        key = v % equal_mod
        if key in seen:
            eh += seen[key]
            if len(equal_hits) < 15:
                equal_hits.append((a,decode(equal_sources[key]),decode(ids)))
        else:
            equal_sources[key] = ids
        seen[key] += 1
    assert count == expected[a]
    all_checks += count*len(orders)
    print("a, free trees, degree-eligible larger orders, unequal hits, equal cross-free ties:",
          a,count,len(orders),uh,eh,flush=True)
print("total degree-eligible (free A, larger piece order) tests:", all_checks)
print("unequal survivors at x=16 (first 15):", unequal_hits)
print("equal cross-free survivors at x=16 (first 15):", equal_hits)
```
