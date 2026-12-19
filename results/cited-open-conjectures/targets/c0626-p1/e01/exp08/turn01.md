```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter

def mask(xs):
    return sum(1 << x for x in set(xs))

def elements(a):
    return [x for x in range(8) if a >> x & 1]

E = [elements(a) for a in range(256)]
add = [[mask(x ^ y for x in E[a] for y in E[b]) for b in range(256)]
       for a in range(256)]
GL = []
for a, b, c in permutations(range(1, 8), 3):
    if c != a ^ b:
        GL.append(tuple((a if x & 1 else 0) ^ (b if x & 2 else 0) ^
                        (c if x & 4 else 0) for x in range(8)))
gm = [[mask(g[x] for x in e) for e in E] for g in GL]

# U is the plane of a most frequent independent pair type. Keeping at
# least two of these triples makes every attained H/U value a FULL U-coset.
# The other punctured planes project to {0}, a line, or a punctured plane.
types = sorted({1} | {1 | (1 << x) for x in range(1, 8)} |
               {mask((x, y, x ^ y)) for x, y in combinations(range(1, 8), 2)})

seen = set()
Fs = []
for F in combinations_with_replacement(range(8), 8):
    if F in seen:
        continue
    for g in GL:
        gf = [g[x] for x in F]
        for z in range(8):
            seen.add(tuple(sorted(x ^ z for x in gf)))
    layers = [1] + [0] * 8
    for x in F:
        for i in range(8, 0, -1):
            layers[i] |= add[layers[i-1]][1 << x]
    Fs.append(layers[::2])  # common translation preserves every even layer
print("projected shared multiset orbits:", len(Fs), "covered:", len(seen))

def intervals(c, p):
    out = [(0, 0, 1), (1, 1, p)]
    if c >= 2:
        out.append((2, c, add[p][p]))
    return out

def private(n, counts, ps):
    # Entry j records full cosets attained by using exactly j triples,
    # including at least two of the dominant type.
    B = [0] * (n - 2)
    for choices in product(*(intervals(c,p) for c,p in zip(counts[1:], ps))):
        lo, hi, sums = 2, counts[0], 1
        for low, high, p in choices:
            lo += low
            hi += high
            sums = add[sums][p]
        for j in range(lo, hi + 1):
            B[j] |= sums
    return tuple(B)

for n in (8, 16):
    hist = Counter()
    survivors = set()
    for m in range(2, n-2):
        for b in range(m+1):
            c = n-3-m-b
            if not 0 <= c <= b:
                continue
            counts = tuple(x for x in (m,b,c) if x)
            Bs = {private(n, counts, ps)
                  for ps in product(types, repeat=len(counts)-1)}
            for B in Bs:
                for F in Fs:
                    def layer(t):
                        v = 0
                        for h, f in enumerate(F):
                            j = t//2-h
                            if 0 <= j < len(B):
                                v |= add[f][B[j]]
                        return v
                    A, D = layer(n), layer(2*n)
                    hist[bool(A & 1), bool(D & 1), A == 255] += 1
                    if not (D & 1) and A != 255:
                        survivors.add((A,D))
    print("n", n, "histogram (short has 0, long has 0, short full):", sorted(hist.items()))
    if all(key[0] for key in hist):
        # If two fibres' full cosets intersect in H/(U0+U1), they meet in H.
        # Identify their 3D quotients compatibly over H/(U0+U1). Testing all
        # GL(3,2) alignments includes this identification even when U0 != U1.
        oriented = {(g[a],g[d]) for a,d in survivors for g in gm}
        compatible = [(a,d,b,e) for a,d in survivors for b,e in oriented
                      if not (a & e or b & d)]
        print("surviving profiles:", len(survivors), "oriented:", len(oriented),
              "compatible ordered pairs:", len(compatible), "first:", compatible[:5])
```
