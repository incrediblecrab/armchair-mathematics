```python
from itertools import combinations, permutations
from collections import Counter, defaultdict

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def append(A, m):
    n = len(A)
    return [s | (((m >> i) & 1) << n) for i, s in enumerate(A)] + [m]

def edgebit(i, j):
    i, j = sorted((i, j))
    return 1 << (j*(j-1)//2 + i)

paths = {sum(edgebit(i,j) for i,j in zip(p,p[1:]))
         for p in permutations(range(6))}
assert len(paths) == 360
bad1, bad2 = defaultdict(set), defaultdict(set)
for p in paths:
    bad1[p & 1023].add(p >> 10)
    if p & (1 << 14):
        bad2[p & 63].add(((p >> 6) & 15, (p >> 10) & 15))

def induced(A, T):
    return sum(edgebit(i,j) for j,v in enumerate(T)
               for i,u in enumerate(T[:j]) if A[u] >> v & 1)

def proj(m, T):
    return sum(((m >> v) & 1) << i for i,v in enumerate(T))

def p6free(A):
    return not any(induced(A,T) in paths for T in combinations(range(len(A)),6))

def singles(A):
    n = len(A)
    invalid = [(T, bad1[f]) for T in combinations(range(n),5)
               if (f := induced(A,T)) in bad1]
    return [m for m in range(1 << n)
            if not any(proj(m,T) in forbidden for T,forbidden in invalid)]

def board(A, types):
    # Named vertices, then unnamed robber types. An unnamed-to-unnamed move
    # requires that the joint extension by that edge is P6-free. Different
    # moves need not coexist, so this board favors the robber in extensions.
    n, t = len(A), len(types)
    B = [s | (1 << i) for i,s in enumerate(A)]
    U = (1 << (n+t))-1
    for i,m in enumerate(types,n):
        for v in bits(m):
            B[v] |= 1 << i
        B.append(m | (U ^ ((1 << n)-1)))
    for T in combinations(range(n),4):
        forbidden = bad2.get(induced(A,T))
        if not forbidden:
            continue
        groups = [0]*16
        for i,m in enumerate(types,n):
            groups[proj(m,T)] |= 1 << i
        for p,q in forbidden:
            if groups[q]:
                for i in bits(groups[p]):
                    B[i] &= ~groups[q]
    for i in range(n,n+t):
        B[i] |= 1 << i  # A pass never requires a distinct vertex.
    return B

pairs = ((0,2,4),(0,4,2),(2,4,0))
def guarded(B, n, a,b,c):
    named = (1 << n)-1
    allow = ((1 << len(B))-1) & ~(B[a] | B[b])
    seen = todo = 1 << 6
    while todo:
        t = todo & -todo
        new = B[t.bit_length()-1] & allow & ~seen
        todo = (todo ^ t) | new
        seen |= new
    W = [seen & ~s for s in B[:n]]
    turns = 1
    while W[c] & 64:
        reach = []
        for m in W:
            s = 0
            for i in bits(m):
                s |= B[i]
            reach.append(s)
        V = W.copy()
        for u in range(n):
            for d in bits(B[u] & named):
                V[u] &= reach[d]
        if V == W:
            return "survives"
        W = V
        turns += 1
    return turns

def profiles(A):
    n = len(A)
    outcomes = []
    for abstract in (False,True):
        types = singles(A) if abstract else []
        # A reply threatened by at least two even anchors is unusable for
        # any guard pair; types with one even neighbor remain available.
        B = board(A,[m for m in types if (m & 21).bit_count() <= 1])
        outcomes.append(tuple(guarded(B,n,*pair) for pair in pairs))
    return tuple(outcomes)

# For root 34, survival must withstand BOTH cop 4->5 with guards 0,2
# AND cop 2->1 with guards 0,4. Jointly name the corresponding replies.
# All cycle replies and passing lose against the respective move.
A = append([(1 << ((i+1)%6)) | (1 << ((i-1)%6)) for i in range(6)],34)
single = singles(A)
options = [[m for m in single if m & 64 and not (m & forbidden)]
           for forbidden in ((1<<0)|(1<<2)|(1<<5),(1<<0)|(1<<4)|(1<<1))]
assert set(options[0]).isdisjoint(options[1])
print("root34 baseline (exact, optimistic):", profiles(A),
      "required escape cycle masks:", [[m & 63 for m in L] for L in options])
counts = Counter()
for y in options[0]:
    for z in options[1]:
        for e in (0,1):
            G = append(append(A,y), z | (e<<7))
            if not p6free(G):
                continue
            result = profiles(G)
            counts[result] += 1
            print("joint root34 core", y&63, z&63, e,
                  "exact and optimistic guard outcomes", result)
print("joint core profile counts", dict(counts))
```
