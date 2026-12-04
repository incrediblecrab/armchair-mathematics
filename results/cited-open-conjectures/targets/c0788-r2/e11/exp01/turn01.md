```python
from itertools import combinations, product
from math import comb, gcd
from collections import Counter

n = 18
U = [a for a in range(n) if gcd(a, n) == 1]
D = (2, 3, 6, 9, 18)
def ker(h):
    return (3 * (h % 2 == 0) - 1) * (36 * (h % 9 == 0) - 8 * (h % 3 == 0) - 1)
def line(a, b, d):
    return min((a*t % d, b*t % d) for t in range(d) if gcd(t, d) == 1)
lines = {line(a, b, n) for a,b in product(range(n), repeat=2) if gcd(a,b,n) == 1}
assert len(lines) == 36
for x,y in product(range(n), repeat=2):
    assert sum(ker(a*x+b*y) for a,b in lines) == 1944 * (x == y == 0)
blocks = Counter(line(a,b,3) for a,b in lines)
triples = Counter(line(a,b,6) for a,b in lines)
assert sorted(blocks.values()) == [9]*4 and sorted(triples.values()) == [3]*12
print("Kernel verified on 324 sums; block/triple sizes:", sorted(blocks.values()), sorted(triples.values()))

# For any row of size c, get the worst possible size of its restricted
# k-sum projection in C_d. Rotate each row mask to a representative.
ALL = (1 << n)-1
def rot(m,y):
    return ((m << y) & ALL) | (m >> (n-y))
def proj(m,d):
    v = 0
    while m:
        v |= m & ((1<<d)-1)
        m >>= d
    return v.bit_count()
seen = bytearray(1<<n)
f = [[[n+1 for d in D] for k in range(c+1)] for c in range(n+1)]
pc = [[proj(m,d) for m in range(1<<n)] for d in D]
for m in range(1<<n):
    if seen[m]: continue
    for j in range(n): seen[rot(m,j)] = 1
    c = m.bit_count()
    B = [1]+[0]*c
    i = 0
    for j in range(n):
        if m>>j & 1:
            i += 1
            for k in range(i,0,-1): B[k] |= rot(B[k-1],j)
    for k,b in enumerate(B):
        for j in range(len(D)):
            f[c][k][j] = min(f[c][k][j], pc[j][b]-1)
del pc
print("Universally full selection lengths per dense row:",
      {c:[k for k in range(1,c) if f[c][k][-1]==17] for c in range(9,19)})

# First exhaustive slice: two heights cannot hold 37 points. Enumerate
# all three-height profiles up to the affine action, including stabilizers.
def aff(H):
    return [(tuple((a*y+b)%n for y in H)) for a in U for b in range(n)]
seenH = set()
stats = Counter()
for H in combinations(range(n),3):
    if H in seenH: continue
    images = aff(H)
    seenH.update(tuple(sorted(I)) for I in images)
    stab = [tuple(H.index(y) for y in I) for I in images if set(I)==set(H)]
    K = [(k,ell,18-k-ell) for k in range(19) for ell in range(19-k)]
    h = [sum(i*y for i,y in zip(v,H)) % 18 for v in K]
    for a in range(1,19):
        for b in range(1,19):
            c = 37-a-b
            if not 1<=c<=18: continue
            C = (a,b,c)
            if any(tuple(C[j] for j in p)<C for p in stab): continue
            stats['orbits'] += 1
            S = 0
            forced = False
            for v,t in zip(K,h):
                i,j,k = v
                if i>a or j>b or k>c: continue
                S += ker(t)*comb(a,i)*comb(b,j)*comb(c,k)
                if t==0 and not forced:
                    forced = all(f[a][i][l]+f[b][j][l]+f[c][k][l] >= d-1
                                 for l,d in enumerate(D))
            if S<=0:
                stats['negative' if S<0 else 'equal'] += 1
                stats['excluded by row occupancy' if forced else 'needs split'] += 1
print("Three-height unrestricted horizontal completions:", dict(stats))
```
