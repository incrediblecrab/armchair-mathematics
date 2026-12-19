```python
from pathlib import Path
from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial, gcd
from time import monotonic
import numpy as np

for directory, pattern in [
    ("/var/cache/apt/archives", "gap-tomlib*.deb"),
    ("/var/cache/pacman/pkg", "gap-packages*.pkg.tar*"),
    (".", "*[Tt][Oo][Mm][Ll][Ii][Bb]*"),
]:
    for path in Path(directory).glob(pattern):
        print("Offline package:", path)

def perm(n, *cycles):
    p = list(range(n))
    for cycle in cycles:
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            p[i-1] = j-1
    return bytes(p)

def audit(name, gens, expected):
    start = monotonic()
    n = len(gens[0])
    identity = bytes(range(n))
    trans = [bytes.maketrans(identity, s) for s in gens]
    el, index, parent, edge = [identity], {identity: 0}, [0], [0]
    for i, p in enumerate(el):
        for j, s in enumerate(trans):
            v = p.translate(s)
            if v not in index:
                index[v] = len(el)
                el.append(v)
                parent.append(i)
                edge.append(j)
    N = len(el)
    assert N == expected and N < 65536
    dtype = np.uint16
    allg = np.arange(N, dtype=dtype)
    right = [np.array([index[p.translate(s)] for p in el], dtype=dtype) for s in trans]
    # T[b,a] is a*b. Construct rows along the Cayley spanning tree.
    T = np.empty((N, N), dtype=dtype)
    T[0] = allg
    for b in range(1, N):
        T[b] = right[edge[b]][T[parent[b]]]
    inv = np.empty(N, dtype=dtype)
    for i, p in enumerate(el):
        v = bytearray(n)
        for j, k in enumerate(p):
            v[k] = j
        inv[i] = index[bytes(v)]
    assert np.all(T[inv, allg] == 0)
    ambient_gens = [index[s] for s in gens]
    conjs = [T[inv[s], T[allg, s]] for s in ambient_gens]
    orders = np.empty(N, dtype=dtype)
    cyc_key = []
    for x in range(N):
        a, powers = x, [0]
        while a:
            powers.append(a)
            a = T[x, a]
        orders[x] = len(powers)
        cyc_key.append(np.array(sorted(powers), dtype=dtype).tobytes())

    # Every proper subgroup has index k with N dividing k!/2: the
    # nonabelian simple group embeds in A_k on its cosets.
    k = 2
    while (factorial(k)//2) % N:
        k += 1
    proper_sizes = [s for s in range(1, N//k+1) if N % s == 0]
    reps, generating, orblen, owner, has_overgroup = [], [], [], {}, []
    def register(H, gs):
        key = H.tobytes()
        if key in owner:
            return owner[key]
        i = len(reps)
        owner[key] = i
        queue = [H]
        for K in queue:
            for conj in conjs:
                L = np.sort(conj[K])
                key = L.tobytes()
                if key not in owner:
                    owner[key] = i
                    queue.append(L)
                else:
                    assert owner[key] == i
        reps.append(H)
        generating.append(gs)
        orblen.append(len(queue))
        has_overgroup.append(False)
        return i

    register(np.array([0], dtype=dtype), ())
    for x, key in enumerate(cyc_key):
        if key not in owner:
            register(np.frombuffer(key, dtype=dtype), (x,))
    cyclic_for_g = np.array([owner[s] for s in cyc_key])
    del cyc_key
    cyclic = np.unique(cyclic_for_g).tolist()
    has_overgroup[0] = True
    for i, H in enumerate(reps):
        if i == 0:
            continue
        h, gs = len(H), generating[i]
        caps = {d: max((s for s in proper_sizes if s > h and s % h == s % d == 0),
                       default=0) for d in set(map(int, orders))}
        if not any(caps.values()):
            continue
        inside = np.zeros(N, dtype=bool)
        inside[H] = True
        normal = np.ones(N, dtype=bool)
        for s in gs:
            normal &= inside[T[inv, T[s, allg]]]
        normal = allg[normal]
        assert len(normal) * orblen[i] == N

        # Label the cosets H*x by their least element.
        cos = np.full(N, N, dtype=dtype)
        cosreps = []
        for x in range(N):
            if cos[x] == N:
                cos[T[x, H]] = x
                cosreps.append(x)
        assert len(cosreps) * h == N
        done = np.zeros(N, dtype=bool)
        for x in cosreps[1:]:
            if done[x]:
                continue
            # Replacing x by h*x, a normalizer conjugate, or its inverse
            # gives the same extension up to conjugacy.
            y = T[inv[normal], T[x, normal]]
            done[cos[y]] = done[cos[inv[y]]] = True
            cap = caps[int(orders[x])]
            if cap < 2*h:
                continue
            seen = inside.copy()
            front = T[x, H]
            seen[front] = True
            size = 2*h
            newgs = gs + (x,)
            while len(front) and size <= cap:
                fresh = []
                for s in newgs:
                    v = T[s, front]
                    v = v[~seen[v]]
                    if len(v):
                        seen[v] = True
                        fresh.append(v)
                        size += len(v)
                if not fresh:
                    break
                front = np.concatenate(fresh)
            if size <= cap:
                assert N % size == 0 and size > h
                register(allg[seen], newgs)
                has_overgroup[i] = True

    # Every subgroup can be built by successive single-element extensions.
    # A proper class is maximal iff none of its extensions was proper.
    mass = {}
    for c in cyclic:
        d = len(reps[c])
        diag, rem = divmod(N, d * orblen[c])
        assert rem == 0
        phi = sum(gcd(a, d) == 1 for a in range(1, d+1))
        mass[c], rem = divmod(N*phi, d*diag)
        assert rem == 0 and mass[c] == np.count_nonzero(cyclic_for_g == c)
    assert sum(mass.values()) == N
    print(name, "|G|", N, "subgroup classes incl G", len(reps)+1,
          "actual subgroups incl G", len(owner)+1, "cyclic classes", len(cyclic),
          "unrestricted mass", sum(mass.values()), flush=True)
    rows = []
    for i, H in enumerate(reps):
        if has_overgroup[i]:
            continue
        h = len(H)
        assert orblen[i]*h == N
        local = Counter(cyclic_for_g[H])
        marks = {}
        for c in cyclic:
            marks[c], rem = divmod((N//h)*local[c], mass[c])
            assert rem == 0
        assert sum(mass[c]*marks[c] for c in cyclic) == N
        omitted = [(len(reps[c]), c, mass[c]) for c in cyclic if marks[c] == 0]
        D = sum(w for _, _, w in omitted)
        rows.append((N//h, h, D, str(Fraction(D,N)), 325*D-89*N, omitted))
    print("(degree, |H|, D, delta, signed margin, omitted (order,class,mass)):")
    for r in sorted(rows):
        print(r)
    print("minimum gap", min(Fraction(r[2],N) for r in rows)-Fraction(89,325),
          "seconds", round(monotonic()-start, 2), flush=True)

audit("A7", [perm(7, tuple(range(1,8))), perm(7, (1,2,3))], 2520)

def normalize(v):
    u = next(a for a in v if a)
    return tuple(a*u % 3 for a in v)

pts = sorted({normalize(v) for v in product(range(3), repeat=3) if any(v)})
l33 = [bytes(pts.index(normalize(f(x,y,z))) for x,y,z in pts)
       for f in (lambda x,y,z:(y,z,x), lambda x,y,z:((x+y)%3,y,z))]
audit("PSL3(3)", l33, 5616)

audit("M11", [perm(11, tuple(range(1,12))),
              perm(11, (3,7,11,8), (4,10,5,6))], 7920)
```
