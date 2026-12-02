```python
from collections import Counter

m, N = 512, 1024
M, F = (1 << m) - 1, (1 << N) - 1
odd = sum(1 << a for a in range(1, m, 2))
cuts = (0, 38, 133, 342, 512)
word = sum(1 << i for l, r in zip(cuts, cuts[1:])
           for i in range(l, r) if (i-l) % 3)

def ix(B):
    while B:
        b = B & -B
        yield b.bit_length()-1
        B ^= b

def rot(B, d, n, mask):
    d %= n
    return ((B << d) & mask) | (B >> (n-d))

def ordered_count(A):
    shifts = [rot(A,-a,N,F) for a in range(N)]
    return sum((A & shifts[a] & shifts[b] & shifts[(a+b) % N]).bit_count()
               for a in ix(A) for b in ix(A & shifts[a]))

baseline = sum(1 << a for a in range(1,N,2)) | sum(1 << a for a in range(4,N,8))
c = ordered_count(baseline)
assert c == 0
print("universal lower witness: all 512 odds + 128 evens, ordered cubes", c, flush=True)

D, P = [], []
for a in range(m):
    S = word & rot(word,-a,m,M)
    d = p = 0
    for i in ix(S):
        d |= rot(S,-i,m,M)
        p |= rot(S,i+1,m,M)
    D.append(d)
    P.append(p)

# For E containing only even half-indices, >128 forces every selected
# a to have an even f missing from D[a], by intersection inside Z_256.
bad = sum(bool((M ^ odd) & ~D[a]) for a in range(2,m,2))
assert bad <= 128

def cover_le(V,G,k):
    while V:
        if k == 0:
            return False
        k -= 1
        C = V
        while C:
            b = C & -C
            V ^= b
            C &= V & G[b.bit_length()-1]
    return True

def test(t):
    O = sum(1 << (2*i+1) for i in ix(rot(word,t,m,M)))
    neg = sum(1 << (-x % N) for x in ix(O))
    Q = [rot(O,-k,N,F) & rot(O,k,N,F) for k in range(N)]
    R = [rot(O,-k,N,F) & rot(neg,k,N,F) for k in range(N)]
    def link(a,u):
        w = Q[(a-u) % N] & R[a+u]
        return (w | (w >> m)) & M

    W = [D[a] | rot(P[a],2*t,m,M) for a in range(m)]
    H = W[:]
    for a in range(m):
        for u in ix(M ^ W[a]):
            if W[u] & (1 << a):
                H[a] |= 1 << u

    G0 = [0]*m
    banned = 1
    for a in range(1,m):
        row = link(a,a)
        ba = 1 << a
        if row & ba:
            banned |= ba
        G0[a] |= row
        for v in ix(row):
            G0[v] |= ba
        if H[a] & ba:
            v = (2*a) % m
            G0[a] |= 1 << v
            G0[v] |= ba

    def conditional(a,V):
        G = G0[:]
        for u in ix(V):
            G[u] |= link(a,u)
            if H[a] & (1 << u):
                v = (a+u) % m
                G[u] |= 1 << v
                G[v] |= 1 << u
            v = (a-u) % m
            if H[u] & (1 << v):
                G[u] |= 1 << v
                G[v] |= 1 << u
        return G

    # In a hypothetical completion of size >=129, remove each anchor
    # once its entire remaining neighborhood has a 127-clique cover.
    V = M ^ banned
    remaining = sorted(ix(V & odd), key=lambda a: (V & ~G0[a]).bit_count())
    cache = {}
    rounds = 0
    while remaining:
        rounds += 1
        failed = []
        for a in remaining:
            ba = 1 << a
            L = V & ~(ba | G0[a])
            if L.bit_count() > 127 and a not in cache:
                cache[a] = conditional(a,L)
            if L.bit_count() <= 127 or cover_le(L,cache[a],127):
                V ^= ba
                cache.pop(a,None)
            else:
                failed.append(a)
        if len(failed) == len(remaining):
            return rounds, failed
        remaining = failed
    return rounds, []

# Multiplying residues by 513 fixes every even and shifts every odd
# index by 256, so these 256 representatives cover all 512 rotations.
hist = Counter()
unresolved = []
for t in range(m//2):
    rounds, left = test(t)
    hist[rounds,len(left)] += 1
    if left:
        unresolved.append((t,left))
    if t % 64 == 63:
        print("rotations represented",2*(t+1),"unresolved representatives",
              len(unresolved),flush=True)
print("even-only exceptional anchors:",bad)
print("(passes, surviving odd half-index anchors): representative counts",sorted(hist.items()))
print("exact even optimum 128 for",512-2*len(unresolved),"of 512 rotations")
print("unresolved (rotation, anchors), first ten:", unresolved[:10])
```
