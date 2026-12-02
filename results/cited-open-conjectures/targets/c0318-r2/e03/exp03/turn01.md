```python
from functools import cache
from collections import Counter, deque
from hashlib import sha256
from time import monotonic
import numpy as np

start = monotonic()
n, K = 13, 16796
chords = [(i, j) for i in range(n) for j in range(i+2, n)
          if (i, j) != (0, n-1)]
bit = {e: 1 << k for k, e in enumerate(chords)}

@cache
def triang(i, j):
    if j-i <= 2:
        return ((),)
    return tuple(left + right + (((i,k),) if k-i > 1 else ())
                 + (((k,j),) if j-k > 1 else ())
                 for k in range(i+1, j)
                 for left in triang(i,k) for right in triang(k,j))

# In the 13-gon, L=0, R=1, and old vertex j has label j+1.
lifts, types, lengths = [], set(), Counter()
for U in triang(0,11):
    D = tuple(sorted([1,11] + [j for i,j in U if i == 0]))
    retained = sum(bit[i+1,j+1] for i,j in U if i)
    lengths[len(D)] += 1
    for x in D:
        spoke = sum(bit[1,j+1] for j in D if 1 < j <= x)
        spoke |= sum(bit[0,j+1] for j in D if x <= j < 11)
        lifts.append(retained | spoke)
        types.add((sum(1 << j for j in D), x, spoke))
P = sorted(lifts)
direct = sorted(sum(bit[e] for e in T) for T in triang(0,12))
assert P == direct and len(set(P)) == 58786
del direct, lifts
triang.cache_clear()

# Verify the no-retained-intersection rule on every ordered pair of
# realizable spoke types. The other chords are on disjoint alphabets.
types = sorted(types)
Dm = np.array([d for d,x,s in types], dtype=np.int32)
X = np.array([x for d,x,s in types])
spoke_bits = sorted({bit[e] for e in chords if e[0] <= 1})
def compact(s):
    return sum(1 << i for i,b in enumerate(spoke_bits) if s & b)
S = np.array([compact(s) for d,x,s in types], dtype=np.int32)
lo = np.zeros(4096, dtype=int)
hi = lo.copy()
for h in range(4096):
    if h & 2 and h & (1 << 11):
        u, v = h & ~2, h & ~(1 << 11)
        lo[h], hi[h] = (u & -u).bit_length()-1, v.bit_length()-1
for d,x,s in types:
    h = Dm & d
    predicted = (np.minimum(X,x) >= lo[h]) | (np.maximum(X,x) <= hi[h])
    assert np.array_equal(predicted, (S & compact(s)) != 0)
print("bases by pivot count:", sorted(lengths.items()),
      "lifts:", len(P), "ordered spoke-type pairs verified:", len(types)**2,
      flush=True)

ear = [bit[tuple(sorted(((i-1)%n,(i+1)%n)))] for i in range(n)]
earbits = sum(ear)
def reflect(t, d):
    return sum(bit[tuple(sorted(((d-i)%n,(d-j)%n)))]
               for i,j in chords if t & bit[i,j])

def incidence(bins):
    tab = [bytearray((len(bins)+7)//8) for _ in chords]
    for k,t in enumerate(bins):
        while t:
            b = t & -t
            tab[b.bit_length()-1][k//8] |= 1 << (k%8)
            t ^= b
    return [int.from_bytes(row,'little') for row in tab]

def options(rows, bins):
    tab, full = incidence(bins), (1 << len(bins))-1
    out = {}
    for t in rows:
        u, bad = t, 0
        while u:
            b = u & -u
            bad |= tab[b.bit_length()-1]
            u ^= b
        out[t] = full ^ bad
    return out

# Exact augmenting paths. A failure only rejects this packing strategy.
def match(rows, opt, m):
    owner = [None]*m
    free = (1 << m)-1
    for t in rows:
        end = opt[t] & free
        if end:
            b = end & -end
            owner[b.bit_length()-1] = t
            free ^= b
            continue
        queue, parent, scanned = deque([t]), {t: None}, 0
        while queue:
            u = queue.popleft()
            end = opt[u] & free
            if end:
                b = end & -end
                free ^= b
                j = b.bit_length()-1
                while True:
                    owner[j] = u
                    if u == t:
                        break
                    u,j = parent[u]
                break
            nxt = opt[u] & ~scanned
            scanned |= nxt
            while nxt:
                b = nxt & -nxt
                nxt ^= b
                j = b.bit_length()-1
                v = owner[j]
                assert v is not None
                if v not in parent:
                    parent[v] = (u,j)
                    queue.append(v)
        else:
            return None
    return owner

# Lossless branches of the interval decision: if pivot t is selected,
# every selected interval consists solely of lifts meeting t. A bin of
# pairwise chord-disjoint lifts contributes at most one pivot in total.
# Start with ALL branches in which t has two ears, up to dihedral symmetry.
digest = sha256()
passed = tested = 0
for d in range(2,7):
    a,b = ear[0],ear[d]
    both = [u for u in P if u&a and u&b]
    left = [u for u in P if u&a and not u&b]
    right = [u for u in P if u&b and not u&a]
    zero = [u for u in P if not u&(a|b)]
    anchors = [u for u in both if u&earbits == a|b and u <= reflect(u,d)]
    opt = options(right,left)
    order = sorted(right,key=lambda u: (opt[u].bit_count(),u))
    paired = match(order,opt,len(left))
    if paired is None:
        print("distance", d, "initial saturated-star pairing failed",
              "anchor orbits",len(anchors),flush=True)
        continue
    assert set(paired) == set(right)
    assert all(not x&y for x,y in zip(left,paired))
    bins = both + [x|y for x,y in zip(left,paired)]
    assert len(bins) == K
    del opt
    opt = options(zero,bins)
    order = sorted(zero,key=lambda u: (opt[u].bit_count(),u))
    failures, sizes = [], []
    for t in anchors:
        if monotonic()-start > 260:
            break
        rows = [u for u in order if u&t]
        sizes.append(len(rows)+len(both)+len(left)+len(right))
        result = match(rows,opt,K)
        tested += 1
        if result is None:
            failures.append(hex(t))
        else:
            assert {u for u in result if u is not None} == set(rows)
            assert all(u is None or not u&v for u,v in zip(result,bins))
            passed += 1
            digest.update(t.to_bytes(9,'little'))
            for v,u in zip(bins,result):
                digest.update(v.to_bytes(9,'little'))
                digest.update((u or 0).to_bytes(9,'little'))
    print("ear distance",d,"orbits tested/available",(len(sizes),len(anchors)),
          "certified",len(sizes)-len(failures),
          "conditional pool min/max",(min(sizes),max(sizes)) if sizes else None,
          "first failed anchors",failures[:4],"seconds",round(monotonic()-start,1),
          flush=True)
    del opt
    if monotonic()-start > 260:
        break
print("certified branches",passed,"of",tested,"packing digest",digest.hexdigest())
```
