```python
from collections import Counter
from itertools import permutations, product
from math import factorial

def edges(order, image):
    return tuple(sorted(zip(order, image)))

def hamiltonian(V):
    root, *rest = V
    out = Counter()
    for tail in permutations(rest):
        cycle = (root,) + tail
        out[edges(cycle, cycle[1:] + cycle[:1])] += 1
    return out

def cycle_count(monomial):
    succ = dict(monomial)
    unseen = set(succ)
    c = 0
    while unseen:
        v = next(iter(unseen))
        c += 1
        while v in unseen:
            unseen.remove(v)
            v = succ[v]
    return c

def rooted_minor_sum(V):
    # Unsigned determinant expansions; reduce modulo 2 after checking multiplicities.
    out = Counter()
    for bits in product((False, True), repeat=len(V)-1):
        S = (V[0],) + tuple(v for v, b in zip(V[1:], bits) if b)
        T = tuple(v for v, b in zip(V[1:], bits) if not b)
        for p, q in product(permutations(S), permutations(T)):
            out[edges(S + T, p + q)] += 1
    return out

def mixed_coefficient(V, a, b):
    distinct, adjacent = Counter(), Counter()
    for old, coeff in hamiltonian(V).items():
        factors = []
        for i, j in old:
            factors.append([
                (0, ((i,j),)),
                (1, ((i,a),(a,j))),
                (2, ((i,b),(b,j))),
                (3, ((i,a),(a,b),(b,j))),
                (3, ((i,b),(b,a),(a,j))),
            ])
        for terms in product(*factors):
            masks = [t[0] for t in terms]
            if sum(bool(m & 1) for m in masks) != 1: continue
            if sum(bool(m & 2) for m in masks) != 1: continue
            key = tuple(sorted(e for _, path in terms for e in path))
            (adjacent if 3 in masks else distinct)[key] += coeff
    return distinct, adjacent

for n in range(1, 6):
    V = tuple(range(n))
    H = hamiltonian(V)
    M = rooted_minor_sum(V)
    assert len(M) == factorial(n)
    assert all(c == 2**(cycle_count(m)-1) for m, c in M.items())
    assert Counter({m: 1 for m,c in M.items() if c % 2}) == H
    print(f"n={n}: checked {len(M)} cover multiplicities; {len(H)} odd")
    if n >= 3:
        D, A = mixed_coefficient(V[:-2], *V[-2:])
        assert D + A == H and not (D.keys() & A.keys())
        print(f"  [st]: {D.total()} distinct-edge + {A.total()} adjacent")
```
