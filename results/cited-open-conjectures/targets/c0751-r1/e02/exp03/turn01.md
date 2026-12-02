```python
from collections import Counter
from itertools import combinations, islice

def bits(b):
    while b:
        t = b & -b
        yield t.bit_length() - 1
        b ^= t

def mask(xs):
    return sum(1 << x for x in xs)

def rot(b, s, n):
    return ((b << s) & ((1 << n) - 1)) | (b >> (n - s))

def orbits(n):
    seen = set()
    out = []
    for a in range(n):
        if a not in seen:
            O = []
            x = a
            while x not in seen:
                seen.add(x)
                O.append(x)
                x = 2*x % n
            out.append(O)
    return out

def chord_blocks(I, n):
    blocks = [[] for _ in range(n)]
    for i, j in combinations(bits(I), 2):
        blocks[(i+j) % n].append((i, j))
    return blocks

def monotone_layers(I, n, seed):
    U = mask(seed)
    sizes = [3]
    while U != I:
        sums = 0
        neg = 0
        for x in bits(U):
            sums |= rot(U ^ (1 << x), x, n)  # sums of DISTINCT infected indices
            neg |= 1 << (-x % n)
        V = U
        for s in bits(sums):
            V |= rot(neg, s, n)
        V &= I
        if V == U:
            return None
        U = V
        sizes.append(U.bit_count())
    return sizes

def paley_minor(I):
    # Evaluate zeta_127 at an element of exact order 127 in F_509.
    n, p = 127, 509
    r = next(a for a in range(2, p) if pow(a, n, p) == 1)
    w = [pow(r, i, p) for i in range(n)]
    vertices = list(bits(I))
    col = {v: j for j, v in enumerate(vertices[3:])}
    k = len(col)
    basis = {}
    pivots = []
    product = 1
    for block in chord_blocks(I, n):
        if not block:
            continue
        a, b = block[0]
        d0 = (w[b] - w[a]) % p
        for i, j in block[1:]:
            d = (w[j] - w[i]) % p
            row = [0]*k
            for v, c in ((j, d0), (i, -d0), (b, -d), (a, d)):
                if v in col:
                    row[col[v]] = (row[col[v]] + c) % p
            for h in range(k):
                t = row[h]
                if not t:
                    continue
                if h in basis:
                    B = basis[h]
                    for l in range(h, k):
                        row[l] = (row[l] - t*B[l]) % p
                else:
                    product = product*t % p
                    inv = pow(t, -1, p)
                    basis[h] = [v*inv % p for v in row]
                    pivots.append(h)
                    break
            if len(pivots) == k:
                inversions = sum(x > y for x, y in combinations(pivots, 2))
                return p, r, vertices[:3], k, (-1)**(inversions % 2)*product % p
    return p, r, vertices[:3], len(pivots), None

P = mask({i*i % 127 for i in range(127)})
print("Paley chord multiplicity histogram:", dict(Counter(map(len, chord_blocks(P, 127)))))
print("Paley (prime, root, pinned vertices, rank, signed minor):", paley_minor(P))
print("Paley seed (0,1,2), cumulative closure sizes:", monotone_layers(P, 127, (0,1,2)))

for n in (63, 85, 127):
    O = orbits(n)
    pos = [mask(o) for o in O]
    neg = [mask((-x % n for x in o)) for o in O]
    reps = [(o[0], o[0]*pow(2, -1, n) % n) for o in O]
    I = J = tested = 0
    survivors = []
    for t in range(1, 1 << len(O)):
        h = (t & -t).bit_length() - 1  # bit toggled by the next Gray-code step
        I ^= pos[h]
        J ^= neg[h]
        if I.bit_count() % 2:
            continue
        tested += 1
        if all(((I & rot(J, s, n)).bit_count() - ((I >> half) & 1)) % 4 == 0
               for s, half in reps):
            survivors.append((t ^ (t >> 1), I))
    print("\nn =", n, "orbit representatives =", [s for s, _ in reps],
          "nonempty even masks tested =", tested, flush=True)
    by_size = Counter()
    seed_trials = Counter()
    missed = []
    for word, I in survivors:
        by_size[I.bit_count()] += 1
        blocks = chord_blocks(I, n)
        assert all(len(block) % 2 == 0 for block in blocks)
        for trial, seed in enumerate(islice(combinations(bits(I), 3), 100), 1):
            if monotone_layers(I, n, seed) is not None:
                seed_trials[trial] += 1
                break
        else:
            missed.append((hex(word), I.bit_count()))
    print("planar all-even:", len(survivors), "by cardinality:", sorted(by_size.items()))
    print("first successful lexicographic seed trial, histogram:", sorted(seed_trials.items()))
    print("unresolved after first 100 seeds (orbit word, cardinality):", missed, flush=True)
```
