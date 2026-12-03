```python
from collections import Counter
from itertools import combinations, product
from math import factorial, prod
import numpy as np

I = tuple(range(16))
T = tuple(combinations(I, 2))

def run(cycles, p):
    k = sum(map(len, cycles))
    def rot(s, h):
        g = list(I)
        for i, a in enumerate(s):
            g[a] = s[(i+h) % len(s)]
        return tuple(g)

    c = list(I)
    gens = []
    for s in cycles:
        t = rot(s, 1)
        for i in s:
            c[i] = t[i]
        h = len(s)
        while h % p == 0:
            h //= p
        if h < len(s):
            gens.append(rot(s, h))
    c = tuple(c)

    def sylow_block(a, m):
        if m > 1:
            h = m // p
            gens.append(rot(tuple(range(a, a+m)), h))
            for j in range(p):
                sylow_block(a+j*h, h)
    a = k
    while a < 16:
        m = 1
        while m*p <= 16-a:
            m *= p
        sylow_block(a, m)
        a += m

    rots = []
    for shifts in product(*(range(len(s)) for s in cycles)):
        r = list(range(k))
        for s, h in zip(cycles, shifts):
            for i, a in enumerate(s):
                r[a] = s[(i+h) % len(s)]
        rots.append((r, sorted(range(k), key=r.__getitem__)))

    cache = {}
    sizes = {}
    def key(g):
        used = (1 << k)-1
        raw = bytearray()
        for i in range(k):
            j, d = g[i], 0
            while j >= k:
                used |= 1 << j
                d += 1
                j = g[j]
            raw.append(16*j+d)
        raw = bytes(raw)
        if raw not in cache:
            variants = {bytes(16*r[raw[i] >> 4]+(raw[i] & 15) for i in inv)
                        for r, inv in rots}
            pair = min(variants), len(variants)
            cache.update(dict.fromkeys(variants, pair))
        head, mult = cache[raw]
        rest, tail = 65535 ^ used, []
        while rest:
            i = (rest & -rest).bit_length()-1
            j, d = i, 0
            while True:
                rest ^= 1 << j
                d += 1
                j = g[j]
                if i == j:
                    break
            tail.append(d)
        v = head + bytes(sorted(tail))
        if v not in sizes:
            sizes[v] = mult*factorial(16-k)//prod(
                a**m*factorial(m) for a, m in Counter(tail).items())
        return v

    # A P-equivariant bijection sends each point orbit to an isomorphic
    # one; the possible image of a single base point determines the map.
    unseen = set(I)
    orbits = []
    while unseen:
        a = min(unseen)
        orb = [a]
        unseen.remove(a)
        for j in orb:
            for t in gens:
                if t[j] in unseen:
                    unseen.remove(t[j])
                    orb.append(t[j])
        orbits.append(orb)
    choices = []
    for src in orbits:
        maps = []
        for dst in orbits:
            if len(src) != len(dst):
                continue
            for b in dst:
                im = {src[0]: b}
                for j in src:
                    if any(im.setdefault(t[j], t[im[j]]) != t[im[j]] for t in gens):
                        break
                else:
                    if len(set(im.values())) == len(src):
                        maps.append((sum(1 << x for x in dst),
                                     tuple(im[j] for j in src)))
        choices.append(maps)

    g = list(I)
    count = Counter()
    reps = [{}, {}]
    def visit(i, used):
        if i == len(orbits):
            v = key(g)
            if v not in count:
                parity = sum(g[a] > g[b] for a, b in T) % 2
                reps[parity][v] = tuple(g)
            count[v] += 1
            return
        for mask, img in choices[i]:
            if mask & used:
                continue
            for j, b in zip(orbits[i], img):
                g[j] = b
            visit(i+1, used | mask)
    visit(0, 0)
    assert all(sizes[v] % p == w % p != 0 for v, w in count.items())

    ft = [(i,j) for i,j in T if
          all({t[i],t[j]} == {i,j} for t in gens)]
    assert len(ft) % p == len(T) % p
    rows = sorted(reps[1])
    ix = {v:i for i,v in enumerate(rows)}
    rhs = np.array([sizes[v] % p for v in rows], dtype=np.int64)
    pins = {key(I), key(c)}
    columns = []
    for v, g in sorted(reps[0].items()):
        if v not in pins and min(sum(a != b for a,b in zip(g,h))
                                 for h in (I,c)) < 5:
            continue
        col = np.zeros(len(rows), dtype=np.int16)
        arr = list(g)
        for i,j in ft:
            arr[i], arr[j] = arr[j], arr[i]
            col[ix[key(arr)]] += 1
            arr[i], arr[j] = arr[j], arr[i]
        if v in pins:
            rhs = (rhs-col) % p
        else:
            columns.append((v,col % p))
    A = (np.column_stack([a for v,a in columns]) if columns
         else np.empty((len(rows),0), dtype=np.int16))
    B = np.column_stack((A,rhs)).astype(np.int16)
    h = 0
    piv = []
    for j in range(A.shape[1]):
        hits = np.flatnonzero(B[h:,j])
        if not len(hits):
            continue
        i = h+int(hits[0])
        B[[h,i]] = B[[i,h]]
        B[h,j:] = B[h,j:]*pow(int(B[h,j]),-1,p) % p
        ids = h+1+np.flatnonzero(B[h+1:,j])
        B[ids,j:] = (B[ids,j:]-B[ids,j,None]*B[h,j:]) % p
        piv.append(j)
        h += 1
        if h == len(rows):
            break
    print("branch",k,"p",p,"|C(P)|",sum(count.values()),"|T^P|",len(ft),
          "prime-to-p rows, free columns, rank:",len(rows),len(columns),h,
          flush=True)
    if np.any(B[h:,-1]):
        print("Restricted column span fails; no full-system conclusion.",flush=True)
        return
    x = np.zeros(len(columns),dtype=np.int64)
    for i in reversed(range(h)):
        x[piv[i]] = (int(B[i,-1])-B[i,:-1]@x) % p
    assert np.array_equal((A@x) % p, rhs)
    # Independent check with all 120 swaps, including rows not fixed by P.
    cover = Counter()
    for v,g in reps[0].items():
        if v in pins:
            for i,j in T:
                a=list(g)
                a[i],a[j]=a[j],a[i]
                cover[key(a)] += 1
    for (v,_),w in zip(columns,x):
        if w:
            a = list(reps[0][v])
            for i,j in T:
                a[i],a[j]=a[j],a[i]
                cover[key(a)] += int(w)
                a[i],a[j]=a[j],a[i]
    assert all((cover[v]-sizes[v]) % p == 0 for v in set(rows)|set(cover))
    # Every remaining odd orbit has cardinality divisible by p: otherwise
    # its stabilizer contains a conjugate of P and it was enumerated above.
    print("FULL pinned quotient verified feasible modulo",p,
          "nonzero free columns",np.count_nonzero(x),flush=True)

for cycles in [((0,1,2,3,4),), ((0,1,2,3),(4,5))]:
    for p in (2,3,5):
        run(cycles,p)
```
