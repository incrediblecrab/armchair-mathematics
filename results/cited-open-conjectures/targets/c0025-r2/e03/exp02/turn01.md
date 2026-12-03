```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import factorial, prod

import numpy as np
from sympy import Poly, symbols

x = symbols("x")

def parity(w):
    return sum(a > b for i, a in enumerate(w) for b in w[i + 1:]) % 2

def split(t):
    return len(set(t)) == len(t) and all(k % 2 for k in t)

def class_key(q):
    seen = set()
    cycles = []
    for a in range(len(q)):
        if a not in seen:
            c = []
            while a not in seen:
                seen.add(a)
                c.append(a)
                a = q[a]
            cycles.append(c)
    cycles.sort(key=len)
    t = tuple(map(len, cycles))
    # Reference cycles are consecutive increasing intervals in length order.
    return t, parity(sum(cycles, [])) if split(t) else None

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def linear_forms(p, d):
    blocks = []
    for r in range(1, d + 1):
        for a in product(range(p), repeat=r):
            if not a[0]:
                continue
            f = Poly.from_list([1, *reversed(a)], x, modulus=p)
            if f.is_irreducible:
                for e in range(1, d // r + 1):
                    coeff = [int(c) % p for c in reversed((f**e).all_coeffs())]
                    blocks.append((a, e, coeff[:-1]))

    def choose(rem, lo):
        if rem == 0:
            yield ()
        for i in range(lo, len(blocks)):
            k = len(blocks[i][2])
            if k <= rem:
                for rest in choose(rem - k, i):
                    yield (blocks[i],) + rest

    yield from choose(d, 0)

def test(p, d):
    n = p**d
    w = np.array([p**i for i in range(d)])
    V = (np.arange(n)[:, None] // w) % p
    def encode(v):
        return (v % p) @ w

    if p % 2:
        odd = []
        for entries in product(range(p), repeat=d*d):
            S = np.array(entries).reshape(d, d)
            q = encode(V @ S.T).tolist()
            if len(set(q)) == n and parity(q):
                odd.append(S)
        odd = np.stack(odd)
        r = encode(V @ odd[0].T)
        rinv = np.argsort(r)

    gl = prod(n - p**i for i in range(d))
    full_mass = even_mass = h_classes = 0
    hit = set()
    for blocks in linear_forms(p, d):
        A = np.zeros((d, d), dtype=int)
        exps = defaultdict(list)
        pivot = {}
        j = 0
        for f, e, coeff in blocks:
            k = len(coeff)
            A[j+1:j+k, j:j+k-1] = np.eye(k-1, dtype=int)
            A[j:j+k, j+k-1] = -np.array(coeff) % p
            exps[f].append(e)
            if f == (p-1,):
                pivot[e] = j
            j += k

        centralizer = 1
        for f, es in exps.items():
            Q = p**len(f)
            ms = Counter(es).values()
            exponent = (sum(min(a, b) for a in es for b in es)
                        - sum(m*(m+1)//2 for m in ms))
            centralizer *= Q**exponent * prod(Q**i - 1 for m in ms
                                               for i in range(1, m+1))
        assert gl % centralizer == 0

        AV = V @ A.T
        if p % 2:
            commuting_odd = odd[np.all((odd @ A - A @ odd) % p == 0,
                                       axis=(1, 2))]
            image = set(encode(V - AV).tolist())

        # Modulo (I-A)V, the centralizer orbits are zero and one orbit
        # for each largest occupied (x-1)-primary block length.
        es = exps.get((p-1,), [])
        for e in [0, *sorted(pivot)]:
            b = np.zeros(d, dtype=int)
            orbit = 1
            if e:
                b[pivot[e]] = 1
                orbit = (p**es.count(e) - 1) * p**sum(k < e for k in es)
            size = (gl // centralizer) * p**(d-len(es)) * orbit
            full_mass += size
            q = encode(AV + b)
            key = class_key(q.tolist())
            if (n - len(key[0])) % 2:
                continue
            even_mass += size
            h_classes += 1
            hit.add(key)
            if p % 2:
                # Odd translations do not occur. An odd linear part S
                # lifts to an affine centralizer iff b-Sb lies in (I-A)V.
                diffs = encode(b - commuting_odd @ b).tolist()
                if not any(v in image for v in diffs):
                    assert size % 2 == 0
                    h_classes += 1
                    hit.add(class_key(r[q[rinv]].tolist()))

    assert full_mass == n * gl and even_mass == full_mass // (2 if p % 2 else 1)
    G = factorial(n) // 2
    total = D = 0
    split_hits = {}
    for t in partitions(n):
        if (n - len(t)) % 2:
            continue
        z = prod(k**m * factorial(m) for k, m in Counter(t).items())
        halves = (0, 1) if split(t) else (None,)
        size = factorial(n) // (z * len(halves))
        for h in halves:
            total += size
            if (t, h) not in hit:
                D += size
        if split(t) and any((t, h) in hit for h in halves):
            split_hits[t] = [h for h in halves if (t, h) in hit]
    assert total == G
    delta = Fraction(D, G)
    if n == 8:
        assert delta == Fraction(13, 45)
    print(f"n={n} |H|={even_mass} H_classes={h_classes} marked_A_classes={len(hit)}")
    print(f"D={D} |A_n|={G} delta={delta} 325D-89|A_n|={325*D-89*G}")
    print("split halves met (0=even transporter, 1=odd; other types miss both):", split_hits)
    if n == 16:
        print("marked cycle types:", sorted({t for t, h in hit}))
    return delta, n

results = [test(p, d) for p, d in [(2,3), (3,2), (2,4), (5,2), (3,3), (2,5)]]
print("minimum among the five new cases (delta, n):", min(results[1:]))
```
