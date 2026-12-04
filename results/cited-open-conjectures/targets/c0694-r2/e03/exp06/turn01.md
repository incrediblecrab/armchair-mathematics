```python
import itertools as it
import numpy as np

# a+5*b represents a+b*z, z^2=2 over F_5.
F = np.arange(25, dtype=np.int32)
a, b = (F % 5)[:, None], (F // 5)[:, None]
c, d = a.T, b.T
add = (a+c) % 5 + 5*((b+d) % 5)
mul = (a*c+2*b*d) % 5 + 5*((a*d+b*c) % 5)
neg = (-F % 5) % 5 + 5*((-(F//5)) % 5)
sub = add[:, neg]
powers = np.stack((F, mul[F, F], mul[mul[F, F], F]), axis=1)
weights = np.array([1, 25, 625], dtype=np.int32)

def moments(pos, words):
    terms = mul[powers[pos][None, :, :], words[:, :, None]]
    return ((terms % 5).sum(axis=1) % 5
            + 5*((terms // 5).sum(axis=1) % 5)).astype(np.int32)

# A supplies two ordinary swaps. B and C independently translate both
# endpoint triples without changing their difference.
A = [2, 3, 5, 8, 11, 14, 16, 19, 22]
rest = sorted(set(range(2, 25)) - set(A))
B, C = rest[::2], rest[1::2]
print("A, B, C:", A, B, C)

def block_moments(block):
    words = np.array(list(it.permutations(block)), dtype=np.int32)
    return np.unique(moments(block, words), axis=0)

MB, MC = block_moments(B), block_moments(C)
covered = np.zeros(25**3, dtype=bool)
for k, u in enumerate(MB, 1):
    covered[add[u, MC] @ weights] = True
    if covered.all():
        break
print("distinct B and C moments:", len(MB), len(MC))
print("common translations certified:", covered.sum(), "B shifts checked:", k)

# delta(p,q,i,j) is the change in moments on swapping positions p,q
# when their original images are i,j.
def delta(p, q, i, j):
    return mul[sub[j, i][..., None], sub[powers[p], powers[q]]]

word = np.array([A], dtype=np.int32)
swapped = word.copy()
swapped[:, [0, 1]] = swapped[:, [1, 0]]
assert np.array_equal(sub[moments(A, swapped), moments(A, word)][0],
                      delta(A[0], A[1], np.int32(A[0]), np.int32(A[1])))

images = np.array(list(it.permutations(A, 4)), dtype=np.int32)
i, j, h, l = images.T
seen = np.zeros(25**3, dtype=bool)
tested = 0
example = None
for p, q, r, s in it.combinations(A, 4):
    for x, y, v, w in [(p,q,r,s), (p,r,q,s), (p,s,q,r)]:
        diffs = sub[delta(x,y,i,j), delta(v,w,h,l)]
        ids = diffs @ weights
        seen[ids] = True
        tested += len(ids)
        if example is None:
            hits = np.flatnonzero(ids == 625)  # difference (0,0,1)
            if len(hits):
                example = ((x,y,v,w), images[hits[0]].tolist())

print("local configurations checked:", tested)
print("distinct oriented differences:", seen.sum(),
      "zero attained:", bool(seen[0]))
print("missing nonzero difference IDs:", (np.flatnonzero(~seen)[np.flatnonzero(~seen) != 0])[:80].tolist())
print("example for difference (0,0,1), positions then images:", example)
if covered.all() and seen[1:].all():
    print("CERTIFIED: every two distinct triples occur among two ordinary-swap neighbors of one message; clique size 15625, only 300 slots.")
```
