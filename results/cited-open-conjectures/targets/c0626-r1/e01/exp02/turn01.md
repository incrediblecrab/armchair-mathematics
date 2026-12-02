```python
from math import comb
from itertools import product

# q=4. A mask that meets the length parity condition but fails the
# zero-sum test must have min(d,r-d)<=2: for nonempty masks |4-j|<=3.
# On the parity-compatible subspace K, take the nearest of 0^r and 1^r.
# This rounding is linear since 3*2<r. The linear residual E has weight
# <=2 everywhere, so it has at most three active coordinates: its mean
# weight is half its support size and is strictly less than 2.
# Normalize all even-weight marker words by XORing the first even word
# into each of them. On K this changes nothing (#even words chosen is
# even); it also leaves K unchanged. Every normalized word is now the
# image of a mask in K (a singleton or a pair with the first even word).
# Thus all words are constant outside the same three sites. Drop r-8
# constant-region sites: d modulo 8 is unchanged, and the length bounds
# cannot become easier. Every obstruction therefore occurs at r=8.
r, q, M = 8, 4, 12
def word(u):
    return (u & 7) ^ (255 if u & 8 else 0)

def indexed(j, d, c):
    z = M-j-d
    if z % 2 or not 0 <= z//2 <= r-d:
        return 0
    t = z//2
    return comb(r-d, t)*sum(comb(d,b) for b in range((-t-c)%q,d+1,q))

# Odd words must pass the singleton obstruction test, hence weight 1 or 7.
# An even word forms a pair with the normalized zero word; this forces
# weight 0, 2 or 8. We search this whole alphabet, not requiring a zero.
alphabet = [(u,c) for u,c in product(range(16),range(4))
            if word(u).bit_count() in (0,1,2,7,8)]
def add(v, a):
    j, s = divmod(v,64)
    u,c = divmod(s,4)
    w,k = a
    return 64*(j+1)+4*(u^w)+(c+k)%4
N = [indexed(v//64,word((v%64)//4).bit_count(),v%4) for v in range(512)]
T = [[add(v,a) for v in range(448)] for a in alphabet]
bad = [[bool(N[w]) for w in t] for t in T]
levels = [0]*8
example = [None]*8
def search(prefix, sums, choices):
    k = len(prefix)
    levels[k] += 1
    if example[k] is None:
        example[k] = prefix
    if k == 7:
        return True
    viable = [a for a in choices if not any(map(bad[a].__getitem__, sums))]
    for i,a in enumerate(viable):
        if search(prefix+(a,), sums+tuple(map(T[a].__getitem__,sums)), viable[i:]):
            return True
    return False

found = search((), (0,), range(len(alphabet)))
print("alphabet",len(alphabet),"levels",levels,"found",found)
def decode(seq):
    return [(word(alphabet[a][0]),alphabet[a][1]) for a in seq]
k = max(i for i,v in enumerate(levels) if v)
ex = example[k]
print("deepest example (binary word as integer, cyclic residue)",decode(ex))
sums = (0,)
for a in ex:
    sums += tuple(map(T[a].__getitem__,sums))
print("N_12",sum(N[s] for s in sums))
if k == 6:
    results = [sum(N[s] + N[T[a][s]] for s in sums) for a in range(len(alphabet))]
    print("minimum N_12 after extending that example in alphabet",min(results),
          "appended marker",decode([results.index(min(results))]))
```
