```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
from collections import Counter
from fractions import Fraction
from math import gcd, factorial
from time import monotonic
import sys
import numpy as np

# Check alternate installation layouts without searching users' directories.
roots = [Path("/opt"), Path("/usr/share"), Path("/usr/local"), Path(sys.prefix)]
patterns = ("gap*/pkg/[Tt][Oo][Mm][Ll][Ii][Bb]*", "share/gap*/pkg/[Tt][Oo][Mm][Ll][Ii][Bb]*",
            "sage*/local/share/gap/pkg/[Tt][Oo][Mm][Ll][Ii][Bb]*",
            "conda/share/gap/pkg/[Tt][Oo][Mm][Ll][Ii][Bb]*",
            "homebrew/opt/gap*/share/gap/pkg/[Tt][Oo][Mm][Ll][Ii][Bb]*",
            "lib/gap*/pkg/[Tt][Oo][Mm][Ll][Ii][Bb]*")
print("Additional TOM installations:",
      sorted({str(p) for root in roots for pat in patterns for p in root.glob(pat)}))
print("Backends:", {k: which(k) for k in ("gap", "sage", "cc", "c++")},
      {k: find_spec(k) is not None for k in ("sage", "libgap", "gappy")}, flush=True)

def alt(n):
    gs = []
    for z in range(2, n):
        s = list(range(n))
        s[0], s[1], s[z] = 1, z, 0
        gs.append(tuple(s))
    return gs

def l2(q):
    if q & (q-1):
        translations = [tuple((x+1) % q for x in range(q)) + (q,)]
        inversion = [(-pow(x, -1, q)) % q for x in range(1, q)]
    else:
        poly = {8: 0b1011, 16: 0b10011}[q]
        def mult(a, b):
            c = 0
            while b:
                if b & 1:
                    c ^= a
                b >>= 1
                a <<= 1
                if a & q:
                    a ^= poly
            return c
        translations = [tuple(x ^ (1 << k) for x in range(q)) + (q,)
                        for k in range(q.bit_length()-1)]
        inversion = [next(y for y in range(1, q) if mult(x, y) == 1)
                     for x in range(1, q)]
    return translations + [tuple([q] + inversion + [0])]

def compute(name, gs, N):
    t0 = monotonic()
    e = tuple(range(len(gs[0])))
    el, idx, tree = [e], {e: 0}, []
    for i, p in enumerate(el):
        for a, g in enumerate(gs):
            h = tuple(p[x] for x in g)
            if h not in idx:
                idx[h] = len(el)
                el.append(h)
                tree.append((i, a))
    assert len(el) == N
    dtype = np.int16 if N < 32768 else np.int32
    right = [np.array([idx[tuple(p[x] for x in g)] for p in el], dtype=dtype) for g in gs]
    # T[j,i] = i*j; construction costs one vector lookup per group element.
    T = np.empty((N, N), dtype=dtype)
    T[0] = np.arange(N)
    for j, (i, a) in enumerate(tree, 1):
        T[j] = right[a][T[i]]
    conjugations = []
    for g in gs:
        j = idx[g]
        inv = int(np.flatnonzero(T[j] == 0)[0])
        conjugations.append(T[j, T[:, inv]])

    def mask(K):
        v = np.zeros(N, dtype=np.uint8)
        v[K] = 1
        return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

    classes, owner = [], {}
    def register(K, gens):
        key = mask(K)
        if key in owner:
            return owner[key]
        i = len(classes)
        owner[key] = i
        orbit, queue = [key], [K]
        for J in queue:
            for c in conjugations:
                L = c[J]
                b = mask(L)
                if b not in owner:
                    owner[b] = i
                    orbit.append(b)
                    queue.append(L)
                else:
                    assert owner[b] == i
        classes.append((K, gens, orbit, key, i))
        return i

    direct = Counter()
    register(np.array([0], dtype=dtype), ())
    register(np.arange(N, dtype=dtype), ())
    for x in range(N):
        K, y = [0], x
        while y:
            K.append(y)
            y = int(T[x, y])
        direct[register(np.array(K, dtype=dtype), (x,))] += 1

    # For every representative H, adjoining one element from each H-double
    # coset exhausts all one-generator extensions up to ambient conjugacy.
    for H, gens, _, _, _ in classes:
        k = N // len(H)
        if len(H) == 1 or k == 1 or all(k % d for d in range(2, int(k**0.5)+1)):
            continue
        cos = np.full(N, -1, dtype=dtype)
        reps = []
        for r in range(N):
            if cos[r] < 0:
                cos[T[r, H]] = len(reps)
                reps.append(r)
        reps = np.array(reps, dtype=dtype)
        assert len(reps) == k and cos.min() == 0
        maps = [cos[T[g, reps]].tolist() for g in gens]
        block = [-1] * k
        first = []
        for u in range(k):
            if block[u] != -1:
                continue
            b = len(first)
            first.append(u)
            block[u] = b
            todo = [u]
            for v in todo:
                for f in maps:
                    w = f[v]
                    if block[w] == -1:
                        block[w] = b
                        todo.append(w)
        block = np.array(block, dtype=dtype)
        element_block = block[cos]
        for u in first[1:]:
            x = int(reps[u])
            dest = block[cos[T[x, reps]]]
            reached = np.zeros(len(first), dtype=bool)
            reached[0] = True
            size = 1
            while size < len(first):
                reached[dest[reached[block]]] = True
                new = np.count_nonzero(reached)
                if new == size:
                    K = np.flatnonzero(reached[element_block]).astype(dtype)
                    register(K, gens + (x,))
                    break
                size = new

    classes.sort(key=lambda t: (len(t[0]), t[3]))
    marks, counts = [], []
    for i, (H, _, orbit, _, orig) in enumerate(classes):
        multiplicity, rem = divmod(N, len(H)*len(orbit))
        assert not rem
        row = {j: multiplicity*v for j, (_, _, _, J, _) in enumerate(classes[:i+1])
               if (v := sum(J & K == J for K in orbit))}
        assert row[0]*len(H) == N and i in row
        x, rem = divmod(N - sum(a*counts[j] for j, a in row.items() if j != i), row[i])
        assert rem == 0 and x == direct[orig]
        if x:
            phi = sum(gcd(z, len(H)) == 1 for z in range(1, len(H)+1))
            assert x == len(orbit)*phi
        marks.append(row)
        counts.append(x)
    assert sum(counts) == N and len(classes[-1][0]) == N
    maximal = set(range(len(classes)-1))
    for i, row in enumerate(marks[:-1]):
        maximal.difference_update(row.keys() - {i})
    rows = []
    for i in sorted(maximal):
        missing = [j for j, c in enumerate(counts) if c and j not in marks[i]]
        mass = sum(counts[j] for j in missing)
        delta = Fraction(mass, N)
        H, gens, _, _, _ = classes[i]
        rows.append((marks[i][0], delta))
        if 325*mass < 89*N:
            print("STRICT", name, "H generators (0-based image lists)", [el[x] for x in gens],
                  "missing (cyclic order, orbit length, generator count in orbit)",
                  [(len(classes[j][0]), len(classes[j][2]), counts[j]) for j in missing],
                  "derangements", mass, "group order", N, flush=True)
    rows.sort()
    if name == "A5":
        assert rows == [(5,Fraction(2,5)), (6,Fraction(1,3)), (10,Fraction(2,5))]
    print("FULL RECONSTRUCTION", name, "classes", len(classes), "maximal", len(rows),
          "degree:delta", " ".join(f"{d}:{v}" for d,v in rows),
          "seconds", round(monotonic()-t0, 2), flush=True)
    return len(classes), rows

start = monotonic()
jobs = [("A5", alt(5), 60), ("A6", alt(6), 360)]
for q in (8, 11, 13, 17):
    jobs.append((f"PSL2({q})", l2(q), q*(q*q-1)//gcd(2,q-1)))
jobs.append(("A7", alt(7), factorial(7)//2))
jobs.append(("PSL2(16)", l2(16), 4080))
results = []
for name, gs, N in jobs:
    if monotonic()-start > 185:
        print("Time reserve reached before", name, flush=True)
        break
    n, rows = compute(name, gs, N)
    results.append((name, n, rows))
print("THIS RUN: tables", len(results), "classes", sum(n for _,n,_ in results),
      "maximal rows", sum(len(r) for _,_,r in results),
      "minimum (delta, group, degree)", min((v,s,d) for s,_,r in results for d,v in r))
```
