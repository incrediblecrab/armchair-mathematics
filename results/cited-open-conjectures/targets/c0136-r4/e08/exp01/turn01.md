```python
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial as F, prod
from sympy import primerange

@cache
def chamber(powers):
    # Integrate prod x_i^a_i (1-x_i)^b_i on 0<x_1<...<x_v<1.
    poly = {0: Q(1)}
    for a, b in powers:
        nxt = {}
        for j in range(b + 1):
            c = (-1)**j * comb(b, j)
            for d, v in poly.items():
                e = d + a + j + 1
                nxt[e] = nxt.get(e, 0) + v*c/e
        poly = nxt
    return sum(poly.values())

@cache
def budget(h):
    return prod(int(p)**(2*h//(p-1)) for p in primerange(5, 2*h+2))

def check_den(x, h):
    d = x.denominator
    for p in (2, 3):
        while d % p == 0:
            d //= p
    assert budget(h) % d == 0, (x, h, d)

def audit(means, loops, mult):
    n = len(means)
    pairs = list(combinations(range(n), 2))
    h = sum(means) + sum(loops) + sum(mult)
    base = [a+b for a,b in zip(means, loops)]
    twos = 2**sum(base)
    local = [F(a)*F(b) for a,b in zip(means, loops)]

    # Independent reference: on each full chamber C(i,j)=x_earlier*(1-x_later).
    direct = Q(0)
    for order in permutations(range(n)):
        lo, hi = base.copy(), base.copy()
        for (i,j), m in zip(pairs, mult):
            if order.index(j) < order.index(i):
                i,j = j,i
            lo[i] += m
            hi[j] += m
        direct += chamber(tuple((lo[i],hi[i]) for i in order))
    direct /= twos*prod(local)*prod(F(m) for m in mult)

    split = Q(0)
    branches = 0
    for keep in product(*(range(m+1) for m in mult)):
        # Keep k copies of min and m-k copies of the negative product.
        adj = [set() for _ in range(n)]
        lo, den = base.copy(), local.copy()
        for (i,j), m, k in zip(pairs, mult, keep):
            r = m-k
            lo[i] += r
            lo[j] += r
            den[i] *= F(r)  # assign once, even across components
            if k:
                adj[i].add(j)
                adj[j].add(i)
        unseen = set(range(n))
        term = Q((-1)**(sum(mult)-sum(keep)), twos)
        debit = 0
        while unseen:
            todo = [min(unseen)]
            unseen.remove(todo[0])
            comp = []
            while todo:
                i = todo.pop()
                comp.append(i)
                for j in adj[i] & unseen:
                    unseen.remove(j)
                    todo.append(j)
            comp_total = Q(0)
            for order in permutations(comp):
                powers, alloc = lo.copy(), den.copy()
                for (i,j), k in zip(pairs, keep):
                    if k and i in comp:
                        earlier = i if order.index(i) < order.index(j) else j
                        powers[earlier] += k
                        alloc[earlier] *= F(k)
                assert all(F(powers[i]) % alloc[i] == 0 for i in comp)
                D = sum(powers[i] + base[i] for i in comp)
                v = len(comp)
                val = chamber(tuple((powers[i],base[i]) for i in order))
                val /= prod(alloc[i] for i in comp)
                assert F(D+v) % val.denominator == 0
                comp_total += val
            debit += D+v-1
            term *= comp_total
        assert debit <= 2*h
        check_den(term, h)
        split += term
        branches += 1
    assert split == direct, (means, loops, mult, split, direct)
    check_den(direct, h)
    return h, branches, direct

def weak(total, slots):
    if slots == 1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in weak(total-i, slots-1):
                yield (i,) + rest

diagrams = branches = 0
for n in range(1,4):
    for h in range(5):
        for v in weak(h, 2*n+n*(n-1)//2):
            _, b, _ = audit(v[:n], v[n:2*n], v[2*n:])
            diagrams += 1
            branches += b
print("Exhaustive labeled diagrams (1-3 vertices, h=0..4):", diagrams,
      "split branches:", branches)

for means, loops, mult in [
    ((0,), (2,), ()),
    ((1,0,0,0), (0,0,0,1), (5,0,0,5,0,3)),
    ((5,0,0), (5,0,0), (2,0,3)),
    ((0,0), (0,0), (25,)),
]:
    h, b, x = audit(means, loops, mult)
    print("means", means, "loops", loops, "parallel counts", mult,
          "h", h, "branches", b, "exact Wick integral", x)
```
