```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
p, inf = 127, 127
inv = np.array([0] + [pow(x, -1, p) for x in range(1, p)], dtype=np.int32)
T = tuple((x + 1) % p for x in range(p)) + (inf,)
S = (inf,) + tuple((-int(inv[x])) % p for x in range(1, p)) + (0,)
seed = (6,9,19,37,57,64,65,66,69,73,78,79,82,90,96,99,100,102,105,110)
words = [seed]
known = {seed}
for w in words:
    for g in (T, S):
        u = tuple(sorted(g[x] for x in w))
        if u not in known:
            known.add(u)
            words.append(u)
assert len(words) == 56896
D = np.zeros((128, len(words)), dtype=bool)
D[np.asarray(words).T, np.arange(len(words))] = True
del words, known
pair_counts = D.astype(np.int32) @ D.T.astype(np.int32)
assert np.all(pair_counts[np.triu_indices(128, 1)] == 1330)
print("shell", D.shape[1], "words through every pair", 1330, flush=True)

# Reference checks using all tetrads, without imposing a Fano plane.
for H, (x, y), want in [
    ((127,0,1,2,3,4,5), (15,77), (574,0)),
    ((127,0,1,2,4,8,16), (5,114), (573,1)),
]:
    ok = D[list(H)].sum(axis=0) == 4
    got = (int(ok.sum()), int((ok & D[x] & D[y]).sum()))
    assert got == want, (H, got)
    print("pooled control", H, (x,y), got, flush=True)

# [x,y] is the determinant of homogeneous coordinate vectors.
q = np.arange(128, dtype=np.int32)
br = (q[:,None] - q) % p
br[inf,:p], br[:p,inf], br[inf,inf] = 1, p-1, 0
ratio = (q[:,None] * inv) % p
ns = np.array([pow(x, 63, p) == p-1 for x in range(p)])
cycle = inv[(1-q) % p]  # 1/(1-x), used only away from infinity, 0 and 1
tr = np.array(list(combinations(range(7), 3)))
rem = np.array([[j for j in range(7) if j not in t] for t in tr])
C = np.array([[comb(max(0,x-2), i) for x in range(128)] for i in range(5)],
             dtype=np.int32)

def normalized_ranks(h):
    a,b,c = (h[:,tr[:,i]] for i in range(3))
    x = h[:,rem]
    ca, cb = br[c,a], br[c,b]
    flip = ns[ca] ^ ns[cb] ^ ns[br[b,a]]
    u = ratio[br[x,b[:,:,None]], br[x,a[:,:,None]]] * ratio[ca,cb][:,:,None] % p
    # 1-u swaps 0 and 1, reversing the determinant square class.
    u = np.where(flip[:,:,None], 128-u, u)
    ranks = []
    for _ in range(3):
        v = np.sort(u, axis=-1)
        ranks.append(sum(C[i+1, v[:,:,i]] for i in range(4)))
        u = cycle[u]
    return np.concatenate(ranks, axis=1)

# Colexicographic enumeration of the four additional coordinates in 2,...,126.
triples = np.array([(a,b,c) for c in range(4,126) for b in range(3,c)
                    for a in range(2,b)], dtype=np.int16)
seen = np.zeros(comb(125,4), dtype=bool)
reps = []
stabs = Counter()
for d in range(5,127):
    base, n = comb(d-2,4), comb(d-2,3)
    todo = np.flatnonzero(~seen[base:base+n])
    for off in range(0, len(todo), 768):
        ix = todo[off:off+768]
        ix = ix[~seen[base+ix]]
        if not len(ix):
            continue
        h = np.empty((len(ix),7), dtype=np.int32)
        h[:,:3], h[:,3:6], h[:,6] = (127,0,1), triples[ix], d
        r = normalized_ranks(h)
        seen[r] = True
        own = base + ix
        keep = r.min(axis=1) == own
        if keep.any():
            sizes = (r[keep] == own[keep,None]).sum(axis=1)
            assert all(105 % int(z) == 0 for z in sizes)
            stabs.update(map(int, sizes))
            reps.extend(map(tuple, h[keep,3:].tolist()))

# Independent Burnside count. Only split elements of orders 3 and 7,
# besides the identity, can stabilize seven points.
G = p*(p*p-1)//2
num = comb(128,7) + comb(128,2)*(2*2*comb(42,2) + 6*18)
assert num % G == 0 and num//G == len(reps)
assert seen.all() and sum((105//s)*n for s,n in stabs.items()) == len(seen)
print("normalized sets", len(seen), "PSL orbits", len(reps),
      "stabilizer histogram", sorted(stabs.items()), "seconds", round(monotonic()-start,1),
      flush=True)

# A plane is encoded by its seven tetrad masks; bit i labels position i of H.
planes = sorted({tuple(sorted(127 ^ ((1<<i)|(1<<j)|(1<<k))
                              for i,j,k in tr.tolist() if v[i]^v[j]^v[k] == 0))
                 for v in permutations(range(1,8))})
assert len(planes) == 30 and all(len(f) == 7 for f in planes)
membership = Counter()
for i, plane in enumerate(planes):
    for t in plane:
        membership[t] |= 1<<i
assert len(membership) == 35 and all(m.bit_count() == 6 for m in membership.values())
ALL = (1<<30)-1

@lru_cache(maxsize=256)
def pair_table(x,y):
    restricted = D[:, D[x] & D[y]]
    assert restricted.shape == (128,1330)
    cols = tuple(int.from_bytes(row.tobytes(), "little")
                 for row in np.packbits(restricted, axis=1, bitorder="little"))
    return cols, {}

def terms_for_head(cols, a):
    parts = [(1<<1330)-1]
    for x in (127,0,1,a):
        v = cols[x]
        parts = [w & ~v for w in parts] + [w & v for w in parts]
    allterms = [(parts[t&15], t>>4, m) for t,m in membership.items()]
    single = [[(parts[t&15], t>>4) for t in f] for f in planes]
    return allterms, single

def screen(pair, a,b,c,d, live):
    cols, cache = pair_table(*pair)
    if a not in cache:
        cache[a] = terms_for_head(cols, a)
    terms, single = cache[a]
    x,y,z = cols[b], cols[c], cols[d]
    u,v,w,t = ~(x|y), x & ~y, y & ~x, x & y
    nz = ~z
    tails = (u&nz,v&nz,w&nz,t&nz,u&z,v&z,w&z,t&z)
    twice = 0
    if live.bit_count() <= 4:
        while live:
            bit = live & -live
            live ^= bit
            n = 0
            for head,j in single[bit.bit_length()-1]:
                n += (head & tails[j]).bit_count()
                if n >= 2:
                    twice |= bit
                    break
    else:
        once = 0
        for head,j,m in terms:
            n = (head & tails[j]).bit_count()
            if n >= 2:
                twice |= m
            elif n == 1:
                twice |= once & m
                once |= m
        twice &= live
    return twice

# Round-robin pair order: disjoint pairs within each round. The omitted
# coordinates 127,0,1 are in every H. Stop only when no plane remains.
pairs = [((s+j)%p,(s-j)%p) for i in range(p) for s in [(90+i)%p]
         for j in range(1,64) if min((s+j)%p,(s-j)%p) >= 2]
assert len({tuple(sorted(pair)) for pair in pairs}) == len(pairs) == comb(125,2)
depth = Counter()
after = Counter()
survivors = []
sample = None
for a,b,c,d in reps:
    h = (a,b,c,d)
    live, steps = ALL, 0
    record = [] if sample is None and h != (2,3,4,5) else None
    for pair in pairs:
        if pair[0] in h or pair[1] in h:
            continue
        old = live
        live = screen(pair, *h, live)
        steps += 1
        after[steps] += live.bit_count()
        if record is not None and live != old:
            record.append((pair, old ^ live))
        if not live:
            break
    if record is not None:
        sample = ((127,0,1,*h), record)
    depth[steps] += 1
    if live:
        assert steps == comb(121,2)
        survivors.append((h, [planes[i] for i in range(30) if (live>>i)&1]))

print("labelled Fano tests on orbit representatives", 30*len(reps))
print("planes still live after 1,2,4,8,16,32,64 pairs",
      [(j,after[j]) for j in (1,2,4,8,16,32,64)])
print("number of pairs to finish an H: histogram", sorted(depth.items()))
print("surviving H", len(survivors), "surviving planes", sum(len(f) for _,f in survivors))
print("first survivors (extra coordinates, plane tetrad masks)", survivors[:10])
if sample is not None:
    H, record = sample
    masks = sum(D[x].astype(np.uint8)<<i for i,x in enumerate(H))
    histogram = Counter()
    union = 0
    for (x,y), failures in record:
        counts = np.bincount(masks[D[x] & D[y]], minlength=128)
        for i in range(30):
            if (failures>>i)&1:
                n = int(counts[list(planes[i])].sum())
                assert n < 2
                histogram[n] += 1
        assert not (union & failures)
        union |= failures
    print("independently recounted sample H", H, "deficient multiplicities", dict(histogram),
          "witness pairs and eliminated plane bitmasks", record)
print("elapsed seconds", round(monotonic()-start,1))
```
