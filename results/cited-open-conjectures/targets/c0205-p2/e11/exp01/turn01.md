```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
import numpy as np

# Both high shores have labels 0..8. The second tree is the transpose
# of the first; 7,8 are the isolates on each shore.
tree = [(0,3),(0,4),(1,4),(0,5),(2,5),(2,6)]
E = tree + [(j,i) for i,j in tree]
hh = [sum(1 << j for i,j in E if i == x) for x in range(9)]
assert len(set(E)) == 12 and hh[7:] == [0,0]
pc = int.bit_count

# On either shore enumerate the high-to-low block by its nine column
# masks. The two twins meet columns 0..4, and leaf 1 meets 0..3.
# Expansion of all nine low vertices forces three distinct opposite
# low neighbors; on both shores the low-low entries thus form a matching.
# Mixed column sums are 3 or 4. All high degrees are 5 since 33+12=45.
free = [0,2,3,4,5,6]
def masks(sizes):
    return [sum(1 << i for i in a) for k in sizes for a in combinations(free,k)]
def packed(c):
    return sum(((c >> i) & 1) << (4*j) for j,i in enumerate(free))
goal = sum((5-pc(hh[i])) << (4*j) for j,i in enumerate(free))
A, B, C = masks([0,1]), masks([1,2]), masks([3,4])
pack = {c:packed(c) for c in set(A+B+C)}
suffix = defaultdict(list)
for cs in combinations_with_replacement(C,4):
    suffix[sum(pack[c] for c in cs)].append(cs)

def matrices():
    for aa in combinations_with_replacement(A,4):
        ag = sum(pack[c] for c in aa)
        left = tuple(c | 386 for c in aa)  # bits 1,7,8
        for b in B:
            for cc in suffix.get(goal-ag-pack[b], ()):
                yield left + (b | 384,) + cc

sets = np.arange(512, dtype=np.int16)
sizes = np.array([pc(i) for i in range(512)], dtype=np.int16)
hit = ((sets[:,None] & sets[None,:]) != 0).astype(np.int8)
# Indexed by (column mask, high subset A): degree-four column inside A.
inside4 = (((sets[:,None] & sets[None,:]) == sets[:,None])
           & (sizes[:,None] == 4)).astype(np.int8)
hn = np.array([pc(sum(1 << j for j in range(9) if hh[j] & u))
               for u in range(512)], dtype=np.int16)  # hh is symmetric
eligible = np.array([sum(1 << z for z,(i,j) in enumerate(E)
                         if (u & hh[j]) == (1 << i))
                     for u in range(512)], dtype=np.int16)

hist, rep = Counter(), {}
counts = [0,0,0]
def screen(batch):
    a = np.asarray(batch, dtype=np.int16)
    counts[0] += len(a)
    nh = hit[a].sum(axis=1, dtype=np.int16) + hn
    highok = (nh[:,1:] >= sizes[1:] + 3).all(axis=1)
    counts[1] += int(highok.sum())
    a, nh = a[highok], nh[highok]
    if not len(a):
        return
    # For nonempty Q of low columns, full expansion is equivalent to
    # |N_mixed(Q)| >= 3 + (# degree-four columns in Q). Its mixed
    # neighborhood has size >=3. Test every possible containing set A.
    nc = inside4[a].sum(axis=1, dtype=np.int16)
    lowok = np.all(nc[:,sizes>=3] <= sizes[sizes>=3]-3, axis=1)
    a, nh = a[lowok], nh[lowok]
    counts[2] += len(a)
    wm = np.bitwise_or.reduce(np.where(nh == sizes+3, eligible, 0), axis=1)
    for row,w in zip(a,wm):
        w = int(w)
        hist[w] += 1
        if w not in rep:
            rep[w] = tuple(map(int,row))

batch = []
for m in matrices():
    batch.append(m)
    if len(batch) == 256:
        screen(batch)
        batch = []
if batch:
    screen(batch)
print("canonical mixed blocks: degrees, then high expansion, then also low expansion:", counts)
print("one-side witness histogram (number witnessed : blocks):",
      sorted(Counter({k:sum(n for w,n in hist.items() if pc(w)==k)
                      for k in {pc(w) for w in hist}}).items()))
print("distinct one-side masks:", len(hist), flush=True)

# A unique-heavy-entry rectangle cannot have low copies on both sides:
# applying pure-low expansion to its low subsets gives size <= 9+9-6+3=15.
# The same holds for a zero rectangle. Therefore the per-shore expansion
# tests suffice jointly, and the two all-high-side witness masks are complete.
# Mixed perfect matchability follows from the tested low expansion since
# at most three low-low neighbors were counted; also exhibit a matching.
def trans(w):
    return ((w & 63) << 6) | (w >> 6)
bt = {w:trans(w) for w in hist}
joint = Counter()
best, pair = -1, None
for u,n in hist.items():
    for v,t in hist.items():
        k = pc(u | bt[v])
        joint[k] += n*t
        if k > best:
            best, pair = k, (u,v)
print("exact joint histogram (ordered canonical block pairs, before low-low pairing):",
      sorted(joint.items()))
if pair is None:
    print("No expanding completion.")
else:
    a,b = (rep[w] for w in pair)
    print("best / 12:", best, "one-side masks:", pair, "mixed column masks:", a,b)
    # Row and column labels 0..8 high, 9..17 low; b specifies the
    # transposed mixed block. Pair deficient low endpoints in order.
    mat = [hh[i] | sum(1 << (9+j) for j,c in enumerate(a) if c & (1<<i))
           for i in range(9)] + list(b)
    da = [j for j,c in enumerate(a) if pc(c)==3]
    db = [i for i,c in enumerate(b) if pc(c)==3]
    assert len(da)==len(db)==3
    for i,j in zip(db,da):
        mat[9+i] |= 1 << (9+j)
    def bits(x):
        while x:
            t = x & -x
            yield t.bit_length()-1
            x ^= t
    full = (1<<18)-1
    owner = [-1]*18
    def augment(i,seen):
        for j in bits(mat[i]):
            if (i<9)==(j<9) or j in seen:
                continue
            seen.add(j)
            if owner[j]<0 or augment(owner[j],seen):
                owner[j] = i
                return True
        return False
    assert all(augment(i,set()) for i in range(18))
    assert sorted(owner)==list(range(18))
    adj = [sum(1<<owner[j] for j in bits(c) if owner[j]!=i)
           for i,c in enumerate(mat)]
    rev = [sum(1<<i for i,c in enumerate(adj) if c & (1<<j)) for j in range(18)]
    heavy = {(i,owner[j]) for i,j in E}
    print("column -> contracted row:", owner)
    print("contracted out-neighbor lists:", [list(bits(c)) for c in adj])
    print("(out,in) multiplicities:", dict(Counter(zip(map(pc,adj),map(pc,rev)))))
    unions = [0]*(1<<18)
    bad = 0
    for u in range(1,1<<18):
        t = u & -u
        n = unions[u] = unions[u^t] | mat[t.bit_length()-1]
        bad += pc(n) < min(18,pc(u)+3)
    print("full bitset expansion scan: failures / nonempty row subsets:", bad,full)
    assert bad==0
    deletions = [sum(1<<i for i in s) for k in range(3)
                 for s in combinations(range(18),k)]
    def reach(g,i,allowed):
        seen = front = 1<<i
        while front:
            n = 0
            for v in bits(front):
                n |= g[v]
            front = n & allowed & ~seen
            seen |= front
        return seen
    for s in deletions:
        alive = full^s
        start = next(bits(alive))
        assert reach(adj,start,alive)==reach(rev,start,alive)==alive
    cert = {}
    for i,c in enumerate(adj):
        for j in bits(c):
            g = adj.copy()
            g[i] ^= 1<<j
            for s in deletions:
                if s & ((1<<i)|(1<<j)):
                    continue
                l = reach(g,i,full^s)
                if not l & (1<<j):
                    r = full ^ (l|s)
                    assert [(v,z) for v in bits(l) for z in bits(adj[v]&r)]==[(i,j)]
                    cert[i,j] = (list(bits(l)),list(bits(s)))
                    break
    witnessed = {e for e in heavy if e in cert}
    predicted = {e for z,(i,j) in enumerate(E)
                 if ((pair[0]|bt[pair[1]])>>z)&1 for e in [(i,owner[j])]}
    assert witnessed == predicted and len(cert)==sum(map(pc,adj))-12+best
    print("strong deletion sets passed:",len(deletions),"critical arcs / arcs:",
          len(cert),sum(map(pc,adj)))
    print("heavy critical arcs, with (L,S); R is the complement:",
          [(e,cert[e]) for e in sorted(witnessed)])
    print("dispensable heavy arcs:",sorted(heavy-witnessed))
    if best==12:
        print("ALL arc partitions (arc,L,S):",[(e,*cert[e]) for e in sorted(cert)])
```
