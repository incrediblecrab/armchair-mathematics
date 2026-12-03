```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import factorial, prod

def cycles(g):
    seen = set()
    out = []
    for x in range(len(g)):
        if x not in seen:
            c = []
            while x not in seen:
                seen.add(x)
                c.append(x)
                x = g[x]
            out.append(c)
    return out

def odd(g):
    return (len(g) - len(cycles(g))) % 2

def invariant_factors(d, p):
    polys = [(a + (1,)) for k in range(1, d + 1)
             for a in product(range(p), repeat=k) if a[0]]

    def divides(f, g):
        r = list(g)
        for k in range(len(g) - len(f), -1, -1):
            t = r[k + len(f) - 1]
            for j, c in enumerate(f):
                r[k + j] = (r[k + j] - t*c) % p
        return not any(r)

    def visit(left, fs):
        if not left:
            yield fs
        for f in polys:
            m = len(f) - 1
            if m <= left and (not fs or divides(fs[-1], f)):
                yield from visit(left - m, fs + (f,))
    yield from visit(d, ())

def experiment(d, p):
    n = p**d
    I = tuple(range(n))
    basis = [p**j for j in range(d)]
    V = [tuple(x // e % p for e in basis) for x in I]

    def encode(v):
        return sum((c % p)*e for c, e in zip(v, basis))

    add = [[encode(a+b for a, b in zip(x, y)) for y in V] for x in V]
    mul = [[encode(t*a for a in x) for x in V] for t in range(p)]

    def extend(images, col):
        return images + tuple(add[mul[t][col]][x]
                              for t in range(1, p) for x in images)

    gl = prod(n - e for e in basis)
    # L is the even linear group. For p=2 all elementary transvections
    # are even; for p=3,5 doubling the first coordinate is odd.
    L = gl if p == 2 else gl//2
    if p != 2:
        s = tuple(encode((2*x[0],) + x[1:]) for x in V)
        assert odd(s)
        si = tuple(s.index(i) for i in I)

    reps = [(I, 1), (tuple(add[1]), n-1)]  # SL is transitive on nonzero vectors.
    for fs in invariant_factors(d, p):
        A = (0,)
        offset = 0
        for f in fs:
            m = len(f)-1
            for j in range(1, m):
                A = extend(A, basis[offset+j])
            col = sum((-f[j] % p)*basis[offset+j] for j in range(m))
            A = extend(A, col)
            offset += m
        if A == I or odd(A):
            continue

        # A commuting linear map is determined by the image w of each
        # cyclic generator, subject to f(A)w=0. Keep invertible maps only.
        choices = []
        for f in fs:
            chains = []
            for w in I:
                v, total, chain = w, 0, []
                for c in f[:-1]:
                    chain.append(v)
                    total = add[total][mul[c][v]]
                    v = A[v]
                if add[total][v] == 0:
                    chains.append(chain)
            choices.append(chains)

        def centralizer(i, images):
            if i == len(choices):
                yield images
                return
            for chain in choices[i]:
                extended = images
                for v in chain:
                    if v in extended:
                        break
                    extended = extend(extended, v)
                else:
                    yield from centralizer(i+1, extended)

        parent = list(I)
        def root(a):
            while a != parent[a]:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a
        def join(a, b):
            parent[root(a)] = root(b)

        # At fixed A, translations act on b by adding (I-A)V;
        # the remaining conjugations act by the even linear centralizer.
        for e in basis:
            u = add[e][mul[-1][A[e]]]
            for b in I:
                join(b, add[b][u])
        full = even = 0
        for C in centralizer(0, (0,)):
            full += 1
            if p == 2 or not odd(C):
                even += 1
                for b in I:
                    join(b, C[b])
        for b, orbit_size in Counter(root(x) for x in I).items():
            g = tuple(add[b][v] for v in A)
            size = (L // even)*orbit_size
            reps.append((g, size))
            if p != 2 and full == even:
                # The GL-class of A splits into two L-classes.
                reps.append((tuple(s[g[si[x]]] for x in I), size))

    assert sum(size for _, size in reps) == n*L
    covered = defaultdict(set)
    for g, _ in reps:
        cs = sorted(cycles(g), key=len)
        typ = tuple(map(len, cs))
        assert (n - len(cs)) % 2 == 0
        if all(k % 2 for k in typ) and len(set(typ)) == len(typ):
            # Canonical cycles occupy consecutive intervals, shortest first.
            conjugator = tuple(x for c in cs for x in c)
            half = "-" if odd(conjugator) else "+"
        else:
            half = "*"
        covered[typ].add(half)

    mass = Fraction()
    print(f"\nn={n}, d={d}, p={p}, |H|={n*L}, H-classes={len(reps)}")
    for typ, halves in sorted(covered.items(), key=lambda item: item[0][::-1]):
        counts = Counter(typ)
        z = prod(k**m * factorial(m) for k, m in counts.items())
        mass += Fraction(2 if "*" in halves else len(halves), z)
        name = " ".join(str(k) if m == 1 else f"{k}^{m}" for k, m in counts.items())
        print(name, ":", "".join(sorted(halves)))
    print("covered types:", len(covered), " covered mass:", mass)
    print("delta:", 1-mass, " delta - 89/325:", 1-mass-Fraction(89, 325))

for d, p in [(2, 5), (3, 3), (5, 2)]:
    experiment(d, p)
```
