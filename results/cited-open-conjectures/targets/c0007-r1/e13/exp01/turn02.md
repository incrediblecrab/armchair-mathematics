```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from time import monotonic

# For the s=26 profile use the two disjoint blocks
# T=C1+C3+D13 (12 vertices) and U=C0+C2+D02 (11 vertices).
# Both are common red neighbourhoods of the opposite anchor pair,
# so must be red-triangle-free as well as ordered-blue-AP6-free.
# Enumerate the ordered catalogues, retaining the two marked anchors.
start = monotonic()
N = 12
sub = [1] * (1 << N)
below = [0] * (1 << N)
for m in range(1, 1 << N):
    b = 1 << (m.bit_length() - 1)
    sub[m] = sub[m ^ b] | (sub[m ^ b] << b)
    below[m] = b - 1

ok = []
for n in range(N):
    full = (1 << n) - 1
    all_masks = (1 << (1 << n)) - 1
    single = []
    for j in range(n):
        single.append(sum(1 << r for r in range(full + 1)
                          if not ((full ^ r) & (full ^ r ^ ((full ^ r) & -(full ^ r))) & (1 << j))))
    t = [all_masks]
    for v in single:
        t += [p & v for p in t]
    ok.append(t)

catalogue = {11: [], 12: []}
counts = [0] * (N + 1)
offset = [n*(n-1)//2 for n in range(N+1)]

def build(n, independent, has_right, four_start, graph):
    counts[n] += 1
    if n >= 11:
        catalogue[n].append(graph)
        if n == 12:
            return
    full = (1 << n) - 1
    # r is the red neighbourhood of the appended vertex f. For blue AP6,
    # f needs blue neighbours a<b where b already starts b-e-c-d.
    opts = independent & ok[n][four_start]
    while opts:
        bit = opts & -opts
        opts ^= bit
        r = bit.bit_length() - 1
        blue = full ^ r
        build(n + 1, independent | ((independent & sub[blue]) << (1 << n)),
              has_right | blue, four_start | (blue & below[has_right & blue]),
              graph | (r << offset[n]))

build(0, 1, 0, 0, 0)
print("ordered catalogue counts through 12:", counts, "seconds", round(monotonic()-start, 1), flush=True)
assert counts[10:] == [3606865, 288512, 301]

def vertices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def adjacency(n, g):
    a = [0]*n
    for j in range(1, n):
        a[j] = (g >> offset[j]) & ((1 << j)-1)
        for i in vertices(a[j]):
            a[i] |= 1 << j
    return a

def descriptor(n, a, i, j):
    # A=C_i minus i, B=C_j minus j, D=vertices blue to both marks.
    A = tuple(vertices(a[j] ^ (1 << i)))
    B = tuple(vertices(a[i] ^ (1 << j)))
    D = tuple(vertices(((1 << n)-1) ^ (a[i] | a[j])))
    assert len(A) == len(B) == 4 and len(D) == n-10
    def pack(v, side):
        return sum(((a[v] >> x) & 1) << t for t, x in enumerate(side))
    return (sum(pack(v,B) << (4*t) for t,v in enumerate(A)),
            tuple((pack(v,A),pack(v,B)) for v in D),
            int(len(D)==2 and bool(a[D[0]] & (1 << D[1]))))

# Canonical under unmarked permutations within each side and within D;
# marks are distinguished and are not interchanged.
P = list(permutations(range(4)))
perm4 = [tuple(sum(((r >> j) & 1) << t for t,j in enumerate(p)) for r in range(16)) for p in P]
@lru_cache(maxsize=200000)
def canon(desc):
    m, neigh, dd = desc
    columns = [sum(((m >> (4*i+j)) & 1) << i for i in range(4)) for j in range(4)]
    best = None
    for ds in set(permutations(neigh)):
        tags = [sum(((b >> j) & 1) << (4+t) for t,(_,b) in enumerate(ds)) for j in range(4)]
        for p in perm4:
            key = (tuple(p[a] for a,_ in ds),
                   tuple(sorted(tags[j] | p[columns[j]] for j in range(4))), dd)
            if best is None or key < best:
                best = key
    return best

# Group each ordered graph by unrooted type before expanding all red-edge
# rootings. This preserves the number of ordered realisations of each type.
def rootings(a):
    high = sum(1 << i for i,row in enumerate(a) if row.bit_count()==5)
    return [(i,j) for i in vertices(high) for j in vertices(a[i] & high)]

rooted = {}
for n in (11,12):
    owner = {}
    types = []
    mult = Counter()
    for g in catalogue[n]:
        a = adjacency(n,g)
        high = sum(1 << i for i,row in enumerate(a) if row.bit_count()==5)
        for i in vertices(high):
            js = a[i] & high
            if js:
                j = (js & -js).bit_length()-1
                break
        else:
            continue
        key = canon(descriptor(n,a,i,j))
        if key not in owner:
            t = len(types)
            frequencies = Counter()
            samples = {}
            for v,w in rootings(a):
                k = canon(descriptor(n,a,v,w))
                assert k not in owner or owner[k] == t
                owner[k] = t
                frequencies[k] += 1
                samples[k] = (g,v,w)
            types.append((frequencies,samples))
        mult[owner[key]] += 1
    rooted[n] = {}
    spectrum = defaultdict(lambda: [0,0,0])
    for t,(freq,samples) in enumerate(types):
        for k,f in freq.items():
            g,i,j = samples[k]
            e = n*(n-1)//2 - g.bit_count()
            rooted[n][k] = (g,i,j,e,f*mult[t])
            spectrum[e][0] += 1
            spectrum[e][1] += f*mult[t]
        spectrum[e][2] += mult[t]
    print(n, "unrooted types having a 5,5 red edge:", len(types),
          "blue edge count -> [distinguished rooted types, ordered marked instances, ordered unmarked graphs]:",
          dict(sorted(spectrum.items())), flush=True)

# For the unique s=26 support profile, the two degree-6 anchors are 0,2.
# N_R(0)=T+C2+v12, N_R(2)=T+C0+v03. Each contains at least 58 blue
# edges by the supplied 18-vertex bound. Their intersection is T.
# The additional blue edges within U not yet counted number e(U)-20.
# Also u=D02 has no incident edges outside U counted by these bounds.
def lex_to_column(n,m):
    return sum(((m >> t) & 1) << (offset[j]+i)
               for t,(i,j) in enumerate(combinations(range(n),2)))

gT = lex_to_column(12,0x55295ebbc15c780)
aT = adjacency(12,gT)
active = {}
for i,j in [(1,5),(1,9),(8,5)]:
    k = canon(descriptor(12,aT,i,j))
    assert k in rooted[12]
    active[i,j] = k
print("specified T root pairs, distinct distinguished types:", len(active),len(set(active.values())))

eT = 66-gT.bit_count()
hist = Counter()
for g,i,j,eU,ordered_count in rooted[11].values():
    a = adjacency(11,g)
    u, = vertices(2047 ^ (a[i] | a[j]))
    deficit = max(0,6-(10-a[u].bit_count()))
    lower = 2*58-eT+eU-20+deficit
    hist[lower,"types"] += 1
    hist[lower,"marked"] += ordered_count
print("e(T) =", eT, "; U types by necessary global blue-edge lower bound (bound, types, marked instances):")
for b in sorted({b for b,_ in hist}):
    print(b,hist[b,"types"],hist[b,"marked"])
print("budget 90 U types retained / total:",sum(hist[b,"types"] for b in range(91)),len(rooted[11]))
```
