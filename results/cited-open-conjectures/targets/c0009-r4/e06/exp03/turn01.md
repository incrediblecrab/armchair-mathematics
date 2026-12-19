```python
from functools import lru_cache
from itertools import combinations, permutations, product
import numpy as np

# Original vertex 5*b+i is vertex i of block b, in A,B,C,D order.
blue = [[False] * 20 for _ in range(20)]
def edge(x, y, value):
    blue[x][y] = blue[y][x] = bool(value)

for b, rows in enumerate(([16,31,16,31,31], [30,30,24,26,0], [31,13,13,13,13])):
    for i, mask in enumerate(rows):
        for j in range(5):
            edge(5*b+i, 5*b+5+j, mask & (1 << j))
for i, j in product(range(5), repeat=2):
    edge(i, 10+j, True)
    edge(5+i, 15+j, True)
    edge(i, 15+j, not any(blue[i][b] and blue[b][c] and blue[c][15+j]
                          for b in range(5,10) for c in range(10,15)))

def certificate(order, a):
    p = tuple(i//2 if i % 2 == 0 else a-1-i//2 for i in range(a))
    paths = [tuple(zip(q, q[1:])) for q in (p, tuple(a-1-i for i in p))]
    red_counts = [sum(all(not blue[s[i]][s[j]] for i,j in path)
                      for s in combinations(order, a)) for path in paths]
    cycles = sum(blue[w][x] and blue[x][y] and blue[y][z] and blue[z][w]
                 for w,x,y,z in combinations(order, 4))
    return (*red_counts, cycles)

base = certificate(range(20), 7)
assert base == (0,0,0), base
perimeters = sum(blue[a][b] and blue[b][c] and blue[c][d] and blue[d][a]
                 for a,b,c,d in product(*(range(5*t,5*t+5) for t in range(4))))
assert perimeters == 0

W, types = [], []
for b, doubles in enumerate(((0,1), (4,), (), (1,))):
    block = range(5*b, 5*b+5)
    labels = list(block) + [5*b+i for i in doubles]
    word = [min(y for y in block if blue[y] == blue[x]) for x in labels]
    types.append(sorted(set(word)))
    W.append(np.array(sorted(set(permutations(word))), dtype=np.uint8))

sizes = [len(w) for w in W]
assert sizes == [35,180,60,20], sizes
circle = tuple((b,i) for b in range(4) for i in range(W[b].shape[1]))
assert len(circle) == 24
print("base certificate", base, "blue perimeters", perimeters, "word counts", sizes, flush=True)

def packed(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

def avoid(pos, ids):
    # Each bit is one candidate order. Keep the actual linear cut in pos.
    m = len(next(iter(ids.values())))
    universe = (1 << m) - 1
    n = len(pos)
    choices = []
    for b,i in pos:
        v = W[b][:,i][ids[b]]
        choices.append([(x, packed(v == x)) for x in types[b]])
    red = [[0]*n for _ in range(n)]
    for i,(b,_) in enumerate(pos):
        for j in range(i+1,n):
            d = pos[j][0]
            if b == d:
                red[i][j] = universe
            elif (b-d) % 2:
                mask = 0
                for x,mx in choices[i]:
                    for y,my in choices[j]:
                        if not blue[x][y]:
                            mask |= mx & my
                red[i][j] = mask

    L = H = red
    for k in range(3,9):
        LL, HH = ([[0]*n for _ in range(n)] for _ in range(2))
        for j in range(k-1,n):
            s = 0
            for i in range(j-k+1,-1,-1):
                s |= H[i+1][j]
                LL[i][j] = red[i][j] & s
        for i in range(n-k+1):
            s = 0
            for j in range(i+k-1,n):
                s |= L[i][j-1]
                HH[i][j] = red[i][j] & s
        L,H = LL,HH
    forbidden = 0
    for i in range(n-7):
        for j in range(i+7,n):
            forbidden |= L[i][j] | H[i][j]
    return universe ^ forbidden

@lru_cache(None)
def pair_ok(b, d, pos):
    u,v = sizes[b], sizes[d]
    bits = avoid(pos, {b: np.repeat(np.arange(u), v), d: np.tile(np.arange(v), u)})
    raw = np.frombuffer(bits.to_bytes((u*v+7)//8, "little"), dtype=np.uint8)
    return np.unpackbits(raw, bitorder="little", count=u*v).astype(bool).reshape(u,v)

tested = projected = hits = 0
first = None
for cut in range(24):
    pos = circle[cut:] + circle[:cut]
    def pair(b,d):
        return pair_ok(b,d,tuple(p for p in pos if p[0] in (b,d)))
    ab,bc,cd,ad = (pair(b,d) for b,d in ((0,1),(1,2),(2,3),(0,3)))
    bcd = bc[:,:,None] & cd[None,:,:]
    passed = found = 0
    for a in range(sizes[0]):
        ib,ic,id_ = np.nonzero(bcd & ab[a,:,None,None] & ad[a,None,None,:])
        passed += len(ib)
        if not len(ib):
            continue
        ids = {0: np.full(len(ib),a), 1: ib, 2: ic, 3: id_}
        good = avoid(pos, ids)
        found += good.bit_count()
        if good and first is None:
            t = (good & -good).bit_length()-1
            words = [W[b][ids[b][t]].tolist() for b in range(4)]
            order = [words[b][i] for b,i in pos]
            cert = certificate(order, 8)
            assert cert == (0,0,0), (words,cut,cert)
            masks = [sum(1 << j for j,y in enumerate(order) if blue[x][y]) for x in order]
            first = (words, cut, cert, masks)
            print("FIRST HIT: words, left rotation, direct certificate, blue row masks:",
                  first, flush=True)
    tested += int(np.prod(sizes))
    projected += passed
    hits += found
    print("cut", cut, "pass all adjacent-pair projections", passed, "full hits", found, flush=True)

assert tested == 181440000
print("TOTAL orders / pass projections / (0,0,0):", tested, projected, hits)
```
