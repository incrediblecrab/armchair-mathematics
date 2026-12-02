```python
from collections import Counter

m, N = 512, 1024
M, F = (1 << m) - 1, (1 << N) - 1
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

def ordered_cubes(A):
    shifts = [rot(A, -a, N, F) for a in range(N)]
    return sum((A & shifts[a] & shifts[b] & shifts[(a+b) % N]).bit_count()
               for a in ix(A) for b in ix(A & shifts[a]))

def color_bound(vertices, forbidden):
    # Partition into cliques of forbidden pairs: at most one per class.
    left = vertices
    k = 0
    while left:
        k += 1
        cand = left
        while cand:
            b = cand & -cand
            v = b.bit_length()-1
            left ^= b
            cand &= left & forbidden[v]
    return k

D = []
P = []
for a in range(m):
    S = word & rot(word, -a, m, M)
    d = p = 0
    for i in ix(S):
        d |= rot(S, -i, m, M)
        p |= rot(S, i+1, m, M)
    D.append(d)
    P.append(p)

# For E confined to even half-indices, |E|>128 requires every selected
# a to have some even half-index missing from D[a].
even_idx = sum(1 << a for a in range(0, m, 2))
bad = sum(bool(even_idx & ~D[a]) for a in range(2, m, 2))
print("nonzero even anchors with a missing even difference:", bad, flush=True)
assert bad <= 128

for t in (0, 1, 2, 38, 133, 255, 342, 511):
    O = sum(1 << (2*i+1) for i in ix(rot(word,t,m,M)))
    if t == 0:
        A = O | sum(1 << (2*a) for a in range(2,m,4))
        print("explicit baseline: evens, total, ordered cubes:",
              128, A.bit_count(), ordered_cubes(A), flush=True)

    neg = sum(1 << (-x % N) for x in ix(O))
    Q = [rot(O,-k,N,F) & rot(O,k,N,F) for k in range(N)]
    R = [rot(O,-k,N,F) & rot(neg,k,N,F) for k in range(N)]
    def odd_link(a,u):
        # Even pair sums 2a,2u,2v have two preimages. For the first,
        # the four odd sums are a+u-v, a-u+v, -a+u+v, a+u+v;
        # the other shifts all four by 512.
        w = Q[(a-u) % N] & R[a+u]
        return (w | (w >> m)) & M

    W = [D[a] | rot(P[a],2*t,m,M) for a in range(m)]
    def schur(a,u):
        return ((W[a] >> u) | (W[u] >> a)) & 1

    forbidden = [0]*m
    banned = 1
    for a in range(1,m):
        row = odd_link(a,a)
        if row >> a & 1:
            banned |= 1 << a
        forbidden[a] |= row
        for v in ix(row):
            forbidden[v] |= 1 << a
        if schur(a,a):
            v = (2*a) % m
            forbidden[a] |= 1 << v
            forbidden[v] |= 1 << a

    # Every completion exceeding the baseline must select some odd a.
    hist = Counter()
    for a in ix((M ^ even_idx) & ~banned):
        allowed = M & ~(banned | forbidden[a] | (1 << a))
        G = forbidden[:]
        for u in ix(allowed):
            G[u] |= odd_link(a,u)
            if schur(a,u):
                v = (a+u) % m
                G[u] |= 1 << v
                G[v] |= 1 << u
            v = (a-u) % m
            if schur(u,v):
                G[u] |= 1 << v
                G[v] |= 1 << u
        # An addend outside 'allowed' can only give an irrelevant edge.
        hist[1 + color_bound(allowed,G)] += 1
    print("rotation", t, "banned singles", banned.bit_count(),
          "odd-anchor upper bounds min/max", min(hist), max(hist),
          "anchors not yet excluded at 129", sum(n for k,n in hist.items() if k>=129),
          flush=True)
```
