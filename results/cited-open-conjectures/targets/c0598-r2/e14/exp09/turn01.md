```python
from collections import Counter
from itertools import combinations
from hashlib import sha256

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def matchings(s, p):
    if not s:
        yield tuple(p)
        return
    i = next(bits(s))
    rest = s ^ (1 << i)
    for j in bits(rest):
        p[i], p[j] = j, i
        yield from matchings(rest ^ (1 << j), p)

M = sorted(matchings(255, [0]*8))  # infinity = 7; vertices indexed by partner tuples
n = len(M)
assert n == 105 and len(set(M)) == n
U = (1 << n) - 1

def image(s, a, t):
    return (s & 128) | sum(1 << ((a*i+t) % 7) for i in bits(s & 127))

canon = [min(image(s, 1, t) for t in range(7)) for s in range(256)]

def chord(f, g):
    left = 255
    cycles = []
    while left:
        start = cur = next(bits(left))
        cyc = []
        while True:
            cyc.append(cur)
            left ^= 1 << cur
            cur = (f if len(cyc) % 2 else g)[cur]
            if cur == start:
                break
        cycles.append(cyc)
    cycles.sort(key=len)
    sizes = tuple(map(len, cycles))
    def support(c):
        return sum(1 << i for i in c)
    if sizes == (2, 2, 4):
        return None
    if sizes == (2, 6):
        return (0, canon[support(cycles[0])])
    if sizes == (4, 4):
        s = support(cycles[0])
        return (1, canon[s ^ 255 if s & 128 else s])
    assert sizes == (8,)
    s = support(cycles[0][::2])
    return (2, canon[s ^ 255 if s & 128 else s])

pairs = [(i, j, chord(M[i], M[j])) for i, j in combinations(range(n), 2)]
keys = sorted({k for _, _, k in pairs if k is not None})
assert Counter(t for t, _ in keys) == {0:4, 1:5, 2:5}
print("bit keys (type 0=6+2, 1=4+4, 2=8; support as integer):", keys, flush=True)
layers = [[0]*n for _ in range(15)]
lab = [[-2]*n for _ in range(n)]
for i, j, k in pairs:
    h = -1 if k is None else keys.index(k)
    lab[i][j] = lab[j][i] = h
    layers[h][i] |= 1 << j
    layers[h][j] |= 1 << i
assert [sum(s.bit_count() for s in row)//2 for row in layers] == [420]*4+[126]*5+[504]*5+[630]
centers = [v for v in range(n) if M[v][7] == 0]
assert len(centers) == 15
def table(start):
    rows = [[0]*n]
    for layer in layers[start:start+7]:
        rows += [[x | y for x, y in zip(row, layer)] for row in rows]
    return rows
lo, hi = table(0), table(7)
def adjacency(m):
    return [x | y | z for x,y,z in zip(lo[m & 127], hi[m >> 7], layers[-1])]

# An induced P7 centered at v has two anticomplete outer edges ab, cd
# outside N[v]. Each connector sees just one endpoint of its own edge,
# neither endpoint of the other edge, and not the other connector.
def path7(A):
    for v in centers:
        V = A[v]
        H = U & ~(V | (1 << v))
        while H:
            ab = H & -H
            a = ab.bit_length()-1
            H ^= ab
            for b in bits(H & A[a]):
                S = V & (A[a] ^ A[b])
                if not S:
                    continue
                avoid = ~(A[a] | A[b])
                T = V & avoid
                if not T:
                    continue
                C = H & avoid
                while C:
                    cb = C & -C
                    c = cb.bit_length()-1
                    C ^= cb
                    for d in bits(C & A[c]):
                        Y = T & (A[c] ^ A[d])
                        if not Y:
                            continue
                        for x in bits(S & ~(A[c] | A[d])):
                            YY = Y & ~A[x]
                            if YY:
                                y = next(bits(YY))
                                return ((*((b,a) if A[x] & ab else (a,b)), x,v,y,
                                         *((c,d) if A[y] & cb else (d,c))))
    return None

def domination(A):
    N = [s | (1 << i) for i,s in enumerate(A)]
    def extend(R, left):
        if not R:
            return ()
        if not left:
            return None
        if left == 1:
            possible = U
            for r in bits(R):
                possible &= N[r]
                if not possible:
                    return None
            return (next(bits(possible)),)
        r = min(bits(R), key=lambda x:N[x].bit_count())
        for c in bits(N[r]):
            tail = extend(R & ~N[c], left-1)
            if tail is not None:
                return (c,)+tail
        return None
    for g in range(1,5):
        for v in centers:
            tail = extend(U & ~N[v], g-1)
            if tail is not None:
                D = (v,)+tail
                assert len(set(D)) == g and all(any(N[c] >> r & 1 for c in D) for r in range(n))
                return D
    return None

perms = [[keys.index((h, canon[image(s,a,0)])) for h,s in keys] for a in range(1,7)]
assert all(sorted(p) == list(range(14)) for p in perms)
size = 1 << 14
seen = set()
allm = (1 << size)-1
on = [allm // ((1 << (1 << j))+1) << (1 << j) for j in range(14)]
covered = 0
free, nodom, examples = {}, [], {}
calls = witnesses = orbits = 0
for m in range(size):
    if m in seen:
        continue
    orbit = {sum(1 << p[j] for j in bits(m)) for p in perms}
    seen.update(orbit)
    orbits += 1
    if any((covered >> t) & 1 for t in orbit):
        continue
    A = adjacency(m)
    P = path7(A)
    calls += 1
    if P is not None:
        assert len(set(P)) == 7
        cube = allm
        for i,j in combinations(range(7),2):
            u,v = P[i],P[j]
            edge = j == i+1
            assert bool(A[u] >> v & 1) == edge
            h = lab[u][v]
            if h >= 0:
                cube &= on[h] if edge else ~on[h]
        assert cube >> m & 1
        covered |= cube
        witnesses += 1
    else:
        D = domination(A)
        g = len(D) if D is not None else 0
        for t in orbit:
            free[t] = g
        if not g:
            nodom.append((m, sorted(orbit)))
        elif g not in examples:
            examples[g] = (m,D,[M[v] for v in D])
assert len(seen) == size and all(not (covered >> m & 1) for m in free)
print("masks, affine orbits, direct path tests, explicit witnesses:",size,orbits,calls,witnesses)
print("P7 present / absent:",size-len(free),len(free))
print("path-free by selected bit count:",sorted(Counter(m.bit_count() for m in free).items()))
print("path-free by exact domination number (0 means >4):",sorted(Counter(free.values()).items()))
print("first example per domination number (mask, vertex IDs, cop partner tuples):",examples)
print("all no-four-set survivors by orbit:",nodom)
print("SHA256 of sorted path-free (2-byte LE mask,1-byte domination code):",
      sha256(b''.join(m.to_bytes(2,'little')+bytes([free[m]]) for m in sorted(free))).hexdigest())
```
