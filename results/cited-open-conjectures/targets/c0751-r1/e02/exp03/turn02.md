```python
from itertools import combinations, product
from sympy import isprime, primefactors

def doubling_orbits(n):
    seen, orbits = set(), []
    for a in range(n):
        if a not in seen:
            orbit = []
            x = a
            while x not in seen:
                orbit.append(x)
                seen.add(x)
                x = 2*x % n
            orbits.append(orbit)
    return orbits

def odd_sums(pairs, n):
    parity = 0
    for a, b in pairs:
        parity ^= 1 << ((a+b) % n)
    return parity

def enumerate_masks(n, O):
    # Independent parity calculation: one bit per endpoint sum, no orbit reduction
    # on sums and no diagonal correction because all chords are unordered pairs.
    internal = [odd_sums(combinations(A, 2), n) for A in O]
    cross = [[odd_sums(product(A, B), n) for B in O[:j]] for j, A in enumerate(O)]
    found = []
    def visit(word, size, parity, marginal):
        if not marginal:
            if size and size % 2 == 0 and parity == 0:
                found.append(word)
            return
        j = len(marginal) - 1
        rest = marginal[:-1]
        visit(word, size, parity, rest)
        visit(word | (1 << j), size + len(O[j]), parity ^ marginal[j],
              [x ^ y for x, y in zip(rest, cross[j])])
    visit(0, 0, 0, internal)
    return sorted(found)

def closure(I, n, seed):
    U = set(seed)
    sizes = [len(U)]
    while len(U) < len(I):
        sums = {(a+b) % n for a, b in combinations(U, 2)}
        new = {v for v in I if v not in U and any((v+t) % n in sums for t in U)}
        if not new:
            return None
        U.update(new)
        sizes.append(len(U))
    return sizes

def minor(I, n, p, root):
    # Blocks in sum order, chords lexicographic; compare each chord to the first.
    # Pin the first three vertices, retain the first independent rows, and give
    # their signed determinant with rows in encounter order and columns increasing.
    blocks = [[] for _ in range(n)]
    for a, b in combinations(I, 2):
        blocks[(a+b) % n].append((a, b))
    w = [pow(root, i, p) for i in range(n)]
    cols = {a: i for i, a in enumerate(I[3:])}
    k = len(cols)
    basis, pivots, det = {}, [], 1
    for block in blocks:
        if not block:
            continue
        a, b = block[0]
        d0 = (w[b]-w[a]) % p
        for i, j in block[1:]:
            d = (w[j]-w[i]) % p
            row = [0]*k
            for v, c in ((j, d0), (i, -d0), (b, -d), (a, d)):
                if v in cols:
                    row[cols[v]] = (row[cols[v]] + c) % p
            for h in range(k):
                t = row[h]
                if not t:
                    continue
                if h in basis:
                    B = basis[h]
                    for l in range(h, k):
                        row[l] = (row[l] - t*B[l]) % p
                else:
                    det = det * t % p
                    inv = pow(t, -1, p)
                    basis[h] = [x*inv % p for x in row]
                    pivots.append(h)
                    break
            if len(pivots) == k:
                sign = (-1)**(sum(x > y for x, y in combinations(pivots, 2)) % 2)
                return k, sign*det % p
    return len(pivots), None

for n in (63, 85, 127):
    O = doubling_orbits(n)
    words = enumerate_masks(n, O)
    p = next(k*n+1 for k in range(1, 1000) if isprime(k*n+1))
    primes = list(map(int, primefactors(n)))
    r = next(x for x in range(2, p) if pow(x, n, p) == 1
             and all(pow(x, n//q, p) != 1 for q in primes))
    print("n, orbit representatives, prime, root:", n, [A[0] for A in O], p, r)
    for word in words:
        I = sorted(a for j, A in enumerate(O) if (word >> j) & 1 for a in A)
        seed, layers = next((T, L) for T in combinations(I, 3)
                            if (L := closure(I, n, T)) is not None)
        print("word, N, seed, cumulative sizes, (rank, signed minor):",
              hex(word), len(I), seed, layers, minor(I, n, p, r), flush=True)
```
