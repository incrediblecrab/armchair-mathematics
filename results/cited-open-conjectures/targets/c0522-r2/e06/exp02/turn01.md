```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb

N = 13
ALL = (1 << 26) - 1
bit = tuple(1 << i for i in range(26))

def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

def vertices(m):
    return tuple(b.bit_length() - 1 for b in bits(m))

@lru_cache(maxsize=8192)
def subsets(m, k):
    if k > m.bit_count():
        return ()
    if k == m.bit_count():
        return (m,)
    return tuple(map(sum, combinations(bits(m), k)))

def oddparts(total, count, lo=1):
    if count == 0:
        if total == 0:
            yield ()
        return
    for p in range(lo, total // count + 1, 2):
        for rest in oddparts(total - p, count - 1, p):
            yield (p,) + rest

patterns = [s for u in range(5) for s in oddparts(10-u, u+2)]
print("Patterns by barrier size:", patterns, flush=True)

@lru_cache(None)
def internal(A, t):
    def folded(x):
        d = x*t % N
        return min(d, N-d)
    return tuple(sorted(map(folded, A)))

@lru_cache(None)
def cross(C, t):
    if not C:
        return ()
    D = [x*t % N for x in C]
    return min(tuple(sorted((x-y) % N for x in D)) for y in D)

def representatives():
    expected = covered = 0
    for c in range(6):
        Cs = sorted({cross(C, 1) for C in combinations(range(N), c)})
        for b in range(1, (7-c)//2+1):
            for a in range(b):  # orient by smaller internal degree
                expected += comb(6,a)*comb(6,b)*comb(13,c)
                for A in combinations(range(1,7), a):
                    for B in combinations(range(1,7), b):
                        for C in Cs:
                            forms = {(internal(A,t), internal(B,t), cross(C,t))
                                     for t in range(1,13)}
                            if (A,B,C) == min(forms):
                                covered += len(forms)*(13 if c else 1)
                                yield A,B,C
    assert covered == expected
    print("Raw triples covered (lower-degree layer first):", covered)

def graph(A,B,C):
    adj = [0]*26
    def add(x,y):
        adj[x] |= bit[y]
        adj[y] |= bit[x]
    for i in range(N):
        for d in A:
            add(i,(i+d)%N)
        for d in B:
            add(N+i,N+(i+d)%N)
        for d in C:
            add(i,N+(i+d)%N)
    return adj

def split(R, sizes, adj):
    # No restriction on edges within a part.
    if len(sizes) == 1:
        return (R,)
    p = sizes[0]
    for P in subsets(R,p):
        T = R ^ P
        if all((T & ~adj[b.bit_length()-1]) == 0 for b in bits(P)):
            tail = split(T,sizes[1:],adj)
            if tail is not None:
                return (P,) + tail
            if p == 1:  # universal vertices in R are interchangeable
                break
    return None

def obstruction(adj, edge=None):
    for shape in patterns:
        n = sum(shape)
        # In a new embedding the added edge crosses two parts. At least
        # one of those parts has a size occurring before the final entry.
        ps = (shape[0],) if edge is None else sorted(set(shape[:-1]))
        for p in ps:
            d = n-p
            sizes = list(shape)
            sizes.remove(p)
            anchors = ((0,None),(13,None)) if edge is None else (edge,edge[::-1])
            for x,y in anchors:
                nx = adj[x]
                if nx.bit_count() < d:
                    continue
                required = 0 if y is None else bit[y]
                for T in subsets(nx ^ required,d-int(y is not None)):
                    R = T | required
                    P = bit[x]
                    if p > 1:
                        common = ALL
                        for z in bits(R):
                            common &= adj[z.bit_length()-1]
                            if common.bit_count() < p:
                                break
                        if common.bit_count() < p:
                            continue
                        helpers = common ^ P  # x is adjacent to all of R
                        for _ in range(p-1):
                            v = helpers & -helpers
                            P |= v
                            helpers ^= v
                    tail = split(R,sizes,adj)
                    if tail is not None:
                        return (P,) + tail
    return None

def missing(A,B,C):
    for d in range(1,7):
        if d not in A:
            yield (0,d)
        if d not in B:
            yield (13,13+d)
    for d in range(13):
        if d not in C:
            yield (0,13+d)

def check(A,B,C):
    adj = graph(A,B,C)
    old = obstruction(adj)
    if old is not None:
        return old, {}
    forced = {}
    for x,y in missing(A,B,C):
        adj[x] |= bit[y]
        adj[y] |= bit[x]
        w = obstruction(adj,(x,y))
        adj[x] ^= bit[y]
        adj[y] ^= bit[x]
        if w is not None:
            forced[x,y] = w
    return None, forced

def certificate(A,B,C,forced):
    h = graph(A,B,C)
    g = [ALL ^ (bit[v] | h[v]) for v in range(26)]
    @lru_cache(None)
    def pm(S):
        if not S:
            return 1
        v = S & -S
        return sum(pm(S ^ v ^ w) for w in bits(S & g[v.bit_length()-1]))
    for (x,y),parts in forced.items():
        core = sum(parts)
        assert core.bit_count() == sum(p.bit_count() for p in parts)
        U = sum(list(bits(ALL ^ core))[:10-core.bit_count()])
        S = core | U
        T = ALL ^ S
        counts = pm(S),pm(S ^ bit[x] ^ bit[y]),pm(T)
        assert counts[0] == counts[1] > 0 and counts[2] > 0
        M = []
        while T:
            v = T & -T
            w = next(w for w in bits(T & g[v.bit_length()-1]) if pm(T ^ v ^ w))
            M.append((v.bit_length()-1,w.bit_length()-1))
            T ^= v | w
        print("edge", (x,y), "parts", tuple(map(vertices,parts)),
              "U", vertices(U), "outside matching", M, "P triple", counts)

total = free = 0
hist = Counter()
base_bad = Counter()
by_c = defaultdict(lambda: [0,0,26])
best = 26
examples = []
ties = 0
for A,B,C in representatives():
    total += 1
    row = by_c[len(C)]
    row[0] += 1
    old,forced = check(A,B,C)
    if old is not None:
        base_bad[tuple(sorted(p.bit_count() for p in old))] += 1
        continue
    free += 1
    row[1] += 1
    hist[len(forced)] += 1
    safe = 25-len(A)-len(B)-len(C)-len(forced)
    row[2] = min(row[2],safe)
    if safe < best:
        best,examples,ties = safe,[],0
    if safe == best:
        ties += 1
        if len(examples) < 3:
            examples.append((A,B,C,forced))

print("Representatives / obstruction-free:",total,free)
print("First obstruction among rejected:",dict(base_bad))
print("Histogram: forced translation orbits -> free representatives:",sorted(hist.items()))
print("Cross size -> [tested, free, minimum safe orbits]:",sorted(by_c.items()))
print("Minimum safe additions:",13*best,"=",best,"translation orbits; ties:",ties)
for A,B,C,forced in examples:
    print("Example: A,B list positive internal offsets; C goes low to high:",A,B,C)
    print("delta(G):",25-2*len(B)-len(C),
          "safe orbit representatives:",sorted(set(missing(A,B,C))-forced.keys()))
    certificate(A,B,C,forced)
```
