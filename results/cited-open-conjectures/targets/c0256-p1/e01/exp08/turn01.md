```python
from itertools import product

N, H = 2048, 64
A = {r + 32*h for r in range(1, 32) for h in range(63) if h % 3}
bits = sum(1 << x for x in A)
rot = [((bits >> x) | (bits << (N-x))) & ((1 << N)-1) for x in range(N)]
xs = sorted(A)
ordered = diagonal = 0
for i, x in enumerate(xs):
    diagonal += int((2*x) % N in A and (3*x) % N in A)
    ax = bits & rot[x]
    for j in range(i, len(xs)):
        y = xs[j]
        s = (x+y) % N
        if s in A:
            ordered += (1 if i == j else 2) * (ax & rot[y] & rot[s]).bit_count()
print("zero shifts and weights: size, ordered cubes, all-equal triples:",
      len(A), ordered, diagonal)

# For disjoint low addresses 1,2,4 all shift terms cancel, even if the
# absolute high coordinates wrap. Enumerate the weights and verify each
# subset in the row's own high coordinate, including that coordinate's wrap.
worst_h = [0]*3
for w in product(range(3), repeat=3):
    h = [next(t for t in range(22,25) if (t+v) % 3 == 1) for v in w]
    for m in range(1,8):
        I = [i for i in range(3) if m >> i & 1]
        q = sum(h[i] for i in I) % H
        assert q < 63 and (q + sum(w[i] for i in I)) % 3
        k = len(I)-1
        worst_h[k] = max(worst_h[k], q)
print("universal disjoint-address witness: maximum required h by subset size:", worst_h)

# Allow arbitrary cutoffs up to 64. In distinct rows r,2r,3r (mod 32),
# normalize x to its row coordinate h. The other coordinates are
# (2h+d)%64 and (3h+e)%64. Allow d,e and all three colors independently:
# this is a superset of every shift/weight choice in the hypothesis.
def mask(j, d, w):
    return sum(1 << h for h in range(H) if (((j*h+d) % H + w) % 3))
M1 = [mask(1,0,w) for w in range(3)]
M2 = [(mask(2,d,w), w) for d in range(H) for w in range(3)]
M3 = [(mask(3,e,w), w) for e in range(H) for w in range(3)]
small = (1 << 32)-1
best_count = best_loss = 100
for w1, a in enumerate(M1):
    for b,w2 in M2:
        ab = a & b
        for c,w3 in M3:
            hits = ab & c
            # One x per distinct 2x gives point-disjoint B3(x,x,x).
            packing = ((hits | (hits >> 32)) & small).bit_count()
            best_count = min(best_count, hits.bit_count())
            baseline_loss = sum(43-M1[w].bit_count() for w in (w1,w2,w3))
            best_loss = min(best_loss, packing + baseline_loss)
print("over all 110592 local parameter tuples: minimum full-row diagonal count,"
      " minimum certified deficit from 3*43:", best_count, best_loss)

edges = [(r, 2*r % 32, 3*r % 32) for r in range(1,32) if r != 16]
edge_masks = [sum(1 << t for t in edge) for edge in edges]
chosen = []
def search(start, used, path):
    global chosen
    if len(path) > len(chosen):
        chosen = path[:]
    if len(path) + (31-used.bit_count())//3 <= len(chosen):
        return
    for i in range(start,len(edges)):
        if not (edge_masks[i] & used):
            search(i+1, used | edge_masks[i], path+[edges[i]])
search(0,0,[])
print("disjoint low-row triples:", chosen)
print("cube-free size upper certificate, row 0 empty, arbitrary cutoffs:",
      31*43-len(chosen)*best_loss, "versus threshold", 5*N//8)
```
