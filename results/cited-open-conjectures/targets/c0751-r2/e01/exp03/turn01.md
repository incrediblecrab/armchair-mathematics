```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb

def vertices(mask, p):
    return tuple(i for i in range(p) if mask >> i & 1)

def dilations(I, p):
    return {sum(1 << (a*i % p) for i in I) for a in range(1, p)}

def monotone_witness(I, p):
    # Return a seed and an infection order; each step records y, x, a, b
    # with x+y = a+b mod p and x,a,b already infected.
    for seed in combinations(I, 3):
        U = set(seed)
        steps = []
        while len(U) < len(I):
            chords = {(a+b) % p: (a, b) for a, b in combinations(sorted(U), 2)}
            step = next(((y, x, *chords[(x+y) % p])
                         for y in I if y not in U for x in sorted(U)
                         if (x+y) % p in chords), None)
            if step is None:
                break
            steps.append(step)
            U.add(step[0])
        if len(U) == len(I):
            return seed, steps
    return None

for p, g in [(37, 10), (43, 6), (61, 13)]:
    assert g != 1 and pow(g, 3, p) == 1
    orbits = sorted({tuple(sorted((i, i*g % p, i*g*g % p)))
                     for i in range(1, p)})
    assert len(orbits)*3 == p-1
    packed = [sum(1 << (6*i) for i in O) for O in orbits]
    low = (1 << (6*p))-1
    bit1 = sum(2 << (6*i) for i in range(p))
    eligible, parity_pass, retained = Counter(), Counter(), Counter()
    classes = defaultdict(set)

    for k in range(len(orbits)+1):
        e = (-3*k) % 4  # whether index zero is included
        n = 3*k+e
        if e > 1 or n < 12:
            continue
        eligible[n] = comb(len(orbits), k)
        for choice in combinations(packed, k):
            F = sum(choice, e)
            square = F*F
            H = (square & low) + (square >> (6*p))
            # Base-64 digit s is 2*c_s + diagonal_s. Even after cyclic
            # folding it is at most n <= 61, so there are no carries.
            if H & bit1:
                continue
            parity_pass[n] += 1
            I = tuple(i for i in range(p) if (F >> (6*i)) & 1)
            c = [0]*p
            for i, j in combinations(I, 2):
                c[(i+j) % p] += 1
            assert len(I) == n and all(
                v % 2 == 0 and v == ((H >> (6*s)) & 63)//2
                for s, v in enumerate(c))
            if n-max(c) < 8:
                continue
            retained[n] += 1
            mask = sum(1 << i for i in I)
            classes[min(dilations(I, p))].add(mask)

    print("p,g =", p, g, "total masks =", 1 << (len(orbits)+1))
    print("size: (eligible, parity pass, retained) =",
          {n: (v, parity_pass[n], retained[n]) for n, v in eligible.items()})
    unresolved = []
    for rep, members in sorted(classes.items()):
        I = vertices(rep, p)
        assert members == dilations(I, p)
        c = Counter((i+j) % p for i, j in combinations(I, 2))
        hist = dict(sorted(Counter(len(I)-c[s] for s in range(p)).items()))
        witness = monotone_witness(I, p)
        if witness is None:
            unresolved.append(hex(rep))
        else:
            seed, steps = witness
            U = set(seed)
            for y, x, a, b in steps:
                assert y in I and y not in U and {x, a, b} <= U
                assert len({y, x, a, b}) == 4 and (y+x-a-b) % p == 0
                U.add(y)
            assert U == set(I)
        # Multiplication by any unit transports the verified congruences,
        # hence the witness, without assuming the polygons are affinely equivalent.
        print("rep, size, multiplicity, occupied-count histogram, seed =",
              hex(rep), len(I), len(members), hist,
              None if witness is None else witness[0])
    print("representatives requiring full contagion or rank:", unresolved, flush=True)
```
