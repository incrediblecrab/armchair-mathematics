```python
from itertools import permutations, combinations
from collections import Counter
import numpy as np

E = tuple(range(5))
S = list(permutations(E))
A = [p for p in S if sum(p[i] > p[j] for i in E for j in range(i+1, 5)) % 2 == 0]
def mul(p, q):
    return tuple(p[i] for i in q)
inv = {p: tuple(p.index(i) for i in E) for p in S}
def conj(x, g):
    return mul(g, mul(x, inv[g]))

classes = sorted({tuple(sorted({conj(x, g) for g in A})) for x in A if x != E},
                 key=lambda K: (len(K), K))
assert [len(K) for K in classes] == [12, 12, 15, 20]
assert {conj(x, next(g for g in S if g not in A)) for x in classes[0]} == set(classes[1])

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def group_order(gens):
    seen, todo = {E}, [E]
    while todo:
        g = todo.pop()
        for h in gens:
            k = mul(g, h)
            if k not in seen:
                seen.add(k)
                todo.append(k)
    return len(seen)

def binary_masks(T):
    n = len(T)
    # D[m] encodes v*v-v. Diagonal terms cancel; add each unordered pair once.
    D = np.zeros(1 << n, dtype=np.uint32)
    for j in range(n):
        L = np.zeros(1 << j, dtype=np.uint32)
        for i in range(j):
            b = 1 << i
            L[b:2*b] = L[:b] ^ ((1 << T[i][j]) ^ (1 << T[j][i]))
        b = 1 << j
        D[b:2*b] = D[:b] ^ L
    return {m for m in map(int, np.flatnonzero(D == 0)) if m and m.bit_count() % 2 == 0}

def square(u, T):
    w = [0] * len(u)
    nz = [i for i, a in enumerate(u) if a]
    for i in nz:
        for j in nz:
            w[T[i][j]] += u[i] * u[j]
    return w

def solve2(cols, rhs):
    piv, kernel = {}, []
    for j, c in enumerate(cols):
        h = 1 << j
        while c:
            k = c.bit_length()-1
            if k not in piv:
                piv[k] = (c, h)
                break
            a, b = piv[k]
            c, h = c ^ a, h ^ b
        else:
            kernel.append(h)
    h = 0
    while rhs:
        k = rhs.bit_length()-1
        if k not in piv:
            return None, kernel
        a, b = piv[k]
        rhs, h = rhs ^ a, h ^ b
    return h, kernel

def affine(h, kernel):
    for k in range(1 << len(kernel)):
        if k:
            h ^= kernel[(k & -k).bit_length()-1]
        yield h

for ci, K in enumerate(classes):
    n = len(K)
    idx = {x:i for i, x in enumerate(K)}
    T = [[idx[conj(x, y)] for y in K] for x in K]
    acts = [[idx[conj(x, g)] for x in K] for g in S if conj(K[0], g) in idx]
    masks = binary_masks(T)
    unseen, orbits = set(masks), []
    while unseen:
        m = min(unseen)
        I = list(bits(m))
        orb = {sum(1 << a[i] for i in I) for a in acts}
        assert orb <= unseen
        unseen -= orb
        orbits.append((group_order([K[i] for i in I]), m, len(orb)))
    orbits.sort(key=lambda t: (-t[0], t[1]))
    print(f"CLASS {ci+1}: n={n}, first permutation={K[0]}, stabilizing automorphisms={len(acts)}, "
          f"nonzero even masks tested={(1<<(n-1))-1}, binary solutions={len(masks)}, "
          f"orbits={len(orbits)}", flush=True)
    stats = Counter()
    reps = []
    for order, m, orbsize in orbits:
        I = list(bits(m))
        v = [(m >> i) & 1 for i in range(n)]
        w = square(v, T)
        assert all((a-b) % 2 == 0 for a,b in zip(v,w))
        rhs = sum((((a-b)//2) % 2) << i for i,(a,b) in enumerate(zip(v,w)))
        rhs |= ((-sum(v)//2) % 2) << n
        cols = []
        for j in range(n):
            c = (1 << j) | (1 << n)
            for i in I:
                c ^= (1 << T[i][j]) ^ (1 << T[j][i])
            cols.append(c)
        h0, ker = solve2(cols, rhs)
        count = 0 if h0 is None else 1 << len(ker)
        reps.append((hex(m), len(I), order, orbsize, count))
        stats["mod4_lifts_at_reps"] += count
        stats["mod4_lifts_all_masks"] += orbsize * count
        if h0 is None:
            continue
        for h in affine(h0, ker):
            r = [v[i] + 2*((h >> i) & 1) for i in range(n)]
            assert sum(r) % 4 == 0
            assert all((a-b) % 4 == 0 for a,b in zip(r,square(r,T)))
            # Within [-2,2], only residue 2 is ambiguous. Start it at -2.
            u = [a if a < 2 else a-4 for a in r]
            amb = [i for i,a in enumerate(r) if a == 2]
            k = -sum(u)//4
            if not (0 <= k <= len(amb)):
                continue
            for pos in combinations(amb, k):
                z = u.copy()
                for i in pos:
                    z[i] += 4
                assert sum(z) == 0 and any(z)
                stats["bounded_vectors_squared_at_reps"] += 1
                zz = square(z, T)
                if zz == z:
                    stats["bounded_hits_at_reps"] += 1
                    print("EXACT HIT: class in coordinate order =", K, "u =", z,
                          "augmentation =", sum(z), "square-minus-u =", [a-b for a,b in zip(zz,z)],
                          flush=True)
    print("orbit rows (lex-order bitmask, weight, generated subgroup order, orbit size, mod4 lifts):",
          reps, flush=True)
    print("counts:", dict(stats), "bounded_hits_at_reps:", stats["bounded_hits_at_reps"], flush=True)
```
