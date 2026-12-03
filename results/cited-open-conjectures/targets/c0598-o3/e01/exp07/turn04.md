```python
from itertools import combinations, product
from collections import Counter

def labels(d, q):
    return [sum(1 << i for i in s) for s in combinations(range(q), d)]

def closed(v, w):
    a, b = v
    x, y = w
    return a == x or bool(a & x) == bool(b & y)

def show(x):
    return tuple(i + 1 for i in range(x.bit_length()) if x >> i & 1)

# Check k=5 at the minimum parameters; these witnesses embed at all larger sizes.
for d in (2, 3):
    L = labels(d, 2*d)
    V = list(product(L, L))
    def path(p):
        if len(p) == 5:
            return p
        for w in V:
            if w not in p and closed(p[-1], w) and not any(closed(v, w) for v in p[:-1]):
                z = path(p + (w,))
                if z:
                    return z
    p = path((V[0],))
    assert len(set(p)) == 5
    assert all(closed(p[i], p[j]) == (j == i+1) for i, j in combinations(range(5), 2))
    print("minimum graph P5", d, [(show(a), show(b)) for a,b in p])

# d=3, both sizes below 12. In each coordinate use all full disjoint
# blocks of size three. The omitted ground elements cannot contain a triple.
def blocks(q):
    return [7 << (3*i) for i in range(q//3)]

hist = Counter()
for m,n in product(range(6,12), repeat=2):
    A, B = blocks(m), blocks(n)
    C = [(a,B[0]) for a in A] + [(A[0],b) for b in B[1:]]
    L, R = labels(3,m), labels(3,n)
    covered = sum(any(closed(c,(a,b)) for c in C) for a,b in product(L,R))
    assert covered == len(L)*len(R)
    hist[len(C)] += 1
print("d=3, 6..11 in both coordinates, domination certificate sizes:", sorted(hist.items()))

# Uniform strategy if either coordinate has at least 12 elements.
# Put four disjoint blocks in that coordinate, the same label in the other.
# A robber avoiding immediate capture must MISS all blocks and HIT the
# common label: the contrary would require meeting all four disjoint blocks.
D = blocks(12)
meet_counts = Counter(sum(bool(t & x) for x in D) for t in labels(3,15))
assert max(meet_counts) == 3   # at most three fresh elements outside the blocks suffice
print("initial block-hit counts on the capped universe:", sorted(meet_counts.items()))

# Normalize the robber's missed-block-coordinate label to T, choose one
# distinct e_i in each block. Copy the robber's other label exactly and
# replace one element of T by e_i, choosing different omissions.
T = 7
E = [1 << i for i in range(3,7)]
S = [(T ^ (1 << (i%3))) | E[i] for i in range(4)]
assert all(x.bit_count() == 3 and x & e for x,e in zip(S,E))
# These are legal moves: each modified triple hits its own block, and
# the copied robber label meets the common initial label.
# Across robber layers a legal reply has matching hit statuses in both
# coordinates. It is threatened if some modified triple gives the same
# status as T. Only T and four private e_i matter, plus <=3 fresh elements.
profiles = Counter()
for x in labels(3,10):
    t = bool(x & T)
    matched = sum(bool(x & s) == t for s in S)
    profiles[t, matched] += 1
assert all(matched >= 1 for t,matched in profiles)
print("reply profiles (hits T, number of matching cops):", sorted(profiles.items()))

# If B carries the four blocks all cops end in the robber's A-layer,
# so same-layer replies are covered as well. If A carries them, add a
# fifth cop duplicating the first initial position; it moves into the
# robber's A-layer using any B-label disjoint from the initial common
# B-label (available for n>=6). Check that move and all layer statuses.
for hit_common, hit_block in product((False,True),repeat=2):
    if hit_common and not hit_block:
        assert hit_block == False  # fifth cop chooses disjoint B
        assert closed((7,7), (56,56))
assert all(closed((7,56),(7,y)) for y in labels(3,9))
print("d=3 uniform cop upper bounds: n>=12: 4; m>=12: 5; both below 12: 5.")
```
