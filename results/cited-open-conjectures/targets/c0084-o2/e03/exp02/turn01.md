```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product

# Faithful simple-root matrices for Cartan rows (2,-1,-1), (-2,2,-1),
# (-6,-3,2). The off-diagonal products are 2, 3, 6 for ab, bc, ac.
def right(M, s):
    if s == 0:
        return tuple((-x, y+x, z+x) for x,y,z in M)
    if s == 1:
        return tuple((x+2*y, -y, z+y) for x,y,z in M)
    return tuple((x+6*z, y+3*z, -z) for x,y,z in M)

identity = ((1,0,0),(0,1,0),(0,0,1))
mat = [identity]
index = {identity: 0}
word = [b'']
step = []
letter = [bytes([s]) for s in range(3)]
for v, M in enumerate(mat):
    if len(word[v]) == 14:
        break
    row = []
    for s in range(3):
        N = right(M, s)
        u = index.get(N)
        if u is None:
            u = index[N] = len(mat)
            mat.append(N)
            word.append(word[v] + letter[s])
        row.append(u)
    step.append(row)

length = list(map(len, word))
def read(p):
    u = 0
    for s in p:
        u = step[u][s]
    return u

assert read((0,1)*4) == read((1,2)*6) == 0
assert all(read((0,1)*k) for k in range(1,4))
assert all(read((1,2)*k) for k in range(1,6))
def text(p):
    return ''.join('abc'[s] for s in p) or 'e'

def blocks(s, t, limit):
    return [bytes((i,j)*(n//2) + (i,)*(n%2))
            for n in range(2,limit+1) for i,j in [(s,t),(t,s)]]

ab, bc = blocks(0,1,4), blocks(1,2,6)
raw, additive, tops = Counter(), Counter(), {}
for pieces in product(ab,bc,ab,bc):
    p = b''.join(pieces)
    L = len(p)
    if L <= 14:
        raw[L] += 1
        w = read(p)
        if length[w] == L:
            additive[L] += 1
            tops.setdefault(w, pieces)

@cache
def down(v):
    p = word[v]
    # Do not discard nonreduced deletion products.
    D = tuple(read(p[:i] + p[i+1:]) for i in range(len(p)))
    assert len(set(D)) == len(p) and all(length[u] < len(p) for u in D)
    return D

# Dihedral isometry h -> (-1)^f h + k modulo m, plus central A1 bit.
@cache
def images(v):
    def image(r, s, m):
        k = f = central = 0
        for g in word[v]:
            if g == r:
                f ^= 1
            elif g == s:
                k = (k + (1 if f == 0 else -1)) % m
                f ^= 1
            else:
                central ^= 1
        return k, f, central
    return image(0,1,4), image(1,2,6)

@cache
def compatible(X,Z):
    return all((f != g if c == d else (k,f) == (h,g))
               for (k,f,c),(h,g,d) in zip(X,Z))

def lowbit_index(mask):
    return (mask & -mask).bit_length() - 1

stats = defaultdict(Counter)
hist_comp, hist_edges, hist_covers = Counter(), Counter(), Counter()
best_key = best = first_positive = None
for w, pieces in sorted(tops.items()):
    L = length[w]
    st = stats[L]
    st['tops'] += 1
    interval = {0}
    for s in b''.join(pieces):
        interval.update(step[u][s] for u in tuple(interval))
    V = sorted(interval)  # BFS IDs are nondecreasing in length.
    idx = {v:i for i,v in enumerate(V)}
    n = len(V)
    up = [[] for _ in V]
    for j,v in enumerate(V):
        for u in down(v):
            up[idx[u]].append(j)
    deg = [length[v] + len(up[i]) for i,v in enumerate(V)]
    assert min(deg) == L and deg[idx[w]] == L
    st['vertices'] += n
    pos = [i for i in range(n) if deg[i] > L]
    st['positive'] += len(pos)
    if not pos:
        continue
    st['irregular_tops'] += 1
    if first_positive is None:
        i = pos[0]
        first_positive = (text(word[w]), L, text(word[V[i]]), deg[i], n)

    by_image = defaultdict(int)
    by_parity = [0,0]
    above = [0]*n
    for i in pos:
        bit = 1 << i
        above[i] = bit
        by_image[images(V[i])] |= bit
        by_parity[length[V[i]] % 2] |= bit
    compat_mask = {}
    for i in reversed(range(n)):
        v = V[i]
        lv = length[v]
        cover = [j for j in up[i] if length[V[j]] == lv+1]
        A = above[i]
        for j in cover:
            A |= above[j]
        above[i] = A
        if deg[i] != L or not A:
            continue
        X = images(v)
        if X not in compat_mask:
            m = 0
            for Z, bits in by_image.items():
                if compatible(X,Z):
                    m |= bits
            compat_mask[X] = m
        odd = A & by_parity[1-lv%2]
        comp = A & compat_mask[X]
        edge = sum(1 << j for j in up[i] if deg[j] > L)
        assert not (edge & ~comp or comp & ~odd)
        nc, ne = comp.bit_count(), edge.bit_count()
        nh = sum(deg[j] > L for j in cover)
        st['zero_below_positive'] += 1
        st['no_compatible'] += nc == 0
        st['no_edge'] += ne == 0
        st['no_cover'] += nh == 0
        st['comparable_triples'] += A.bit_count()
        st['odd_triples'] += odd.bit_count()
        st['compatible_triples'] += nc
        st['edge_triples'] += ne
        hist_comp[nc] += 1
        hist_edges[ne] += 1
        hist_covers[nh] += 1
        key = (ne, nh, L, nc, word[w], word[v])
        if best_key is None or key < best_key:
            best_key = key
            j = lowbit_index((comp & ~edge) or (A & ~edge) or A)
            best = dict(w=text(word[w]), blocks=list(map(text,pieces)), L=L,
                        interval_size=n, x=text(word[v]), dx=deg[i],
                        z=text(word[V[j]]), dz=deg[j], z_compatible=bool(comp & (1<<j)),
                        z_adjacent=bool(edge & (1<<j)), positives_above=A.bit_count(),
                        compatible_positives=nc, positive_edges=ne, positive_covers=nh,
                        all_upward_neighbors=[(text(word[V[k]]),deg[k]) for k in up[i]])
    assert above[idx[0]].bit_count() == len(pos)

keys = ('tops','vertices','irregular_tops','positive','zero_below_positive',
        'no_compatible','no_edge','no_cover','comparable_triples','odd_triples',
        'compatible_triples','edge_triples')
print('L raw_block_tuples additive_block_tuples', *keys)
for L in sorted(raw):
    print(L, raw[L], additive[L], *(stats[L][k] for k in keys))
total = sum(stats.values(), Counter())
print('TOTAL', sum(raw.values()), sum(additive.values()), *(total[k] for k in keys))
for name,hist in [('compatible',hist_comp),('positive_edges',hist_edges),('positive_covers',hist_covers)]:
    print(name, 'histogram (count per x,w : frequency)', sorted(hist.items()))
print('First irregular example (w,L,z,dz,interval size):', first_positive)
print('Minimum positive-edge example, prioritizing any counterexample:', best)
```
