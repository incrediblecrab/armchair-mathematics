```python
from itertools import product, combinations
from collections import Counter
import numpy as np

h = (0, 1, 4, 8, 7, 3)
frame = [(0,1,6), (0,2,4), (0,4,6), (1,4,6),
         (2,4,8), (3,5,7), (3,5,8), (5,7,8)]
outer = (0,2,8,3)

def adjacency(faces):
    n = [set() for _ in range(15)]
    for f in faces:
        for a,b in zip(f, f[1:] + f[:1]):
            n[a].add(b)
            n[b].add(a)
    return n

fn = adjacency(frame + [outer, h])
assert [fn[v] for v in (6,2,5)] == [{0,1,4}, {0,4,8}, {3,7,8}]

def cap(word):
    i = j = 0
    seen, faces = set(), []
    for s in word:
        key = (i % 6, j % 5)
        if key in seen:
            return None
        seen.add(key)
        a,b = h[i % 6], 9 + j % 5
        if s == 'O':
            i += 1
            faces.append((a,h[i % 6],b))
        else:
            j += 1
            faces.append((a,b,9 + j % 5))
    assert (i,j) == (6,5)
    return faces + [(9+j, 9+(j+1)%5, 14) for j in range(5)]

# Root at the unique outer advance h[0] -> h[1], and name its inner vertex 9.
bands = {}
for op in combinations(range(1,11), 5):
    word = ''.join('O' if k == 0 or k in op else 'I' for k in range(11))
    faces = cap(word)
    if faces is not None:
        bands[word] = faces

# Push the three necessary rim filters before materializing cap states.
# Fix rainbow 014 to 012: each retained row represents exactly 24 labeled words.
frame_rows = []
for tail in product(range(4), repeat=3):
    rim = (0,1,2) + tail
    c = dict(zip(h, rim))
    triples = [{c[u] for u in fn[v]} for v in (6,2,5)]
    if not all(len(t) == 3 for t in triples):
        continue
    c[6],c[2],c[5] = [next(iter(set(range(4))-t)) for t in triples]
    fm = [sum(1 << x for x in {c[u] for u in fn[v]}) for v in h]
    # If all ports already see three colors in this frame extension, keeping
    # only this extension loses no existential closing state for this rim.
    assert all(x.bit_count() >= 3 for x in fm)
    frame_rows.append((rim,c,fm))

print("simple rooted bands", len(bands), "of", 252,
      "compatible normalized/labeled rims", len(frame_rows), 24*len(frame_rows))
pop = np.array([x.bit_count() for x in range(16)], dtype=np.uint8)
inside = np.array(list(product(range(4), repeat=6)), dtype=np.uint8).T.copy()
C = np.zeros((15,4096), dtype=np.uint8)
C[9:] = inside
unmarked = Counter()
universal = Counter()
num_states = 0
num_maps = 0
worst = None
no_universal = []
example = None
for word,faces in bands.items():
    n = adjacency(faces)
    viable, strong, maps_here = 0, 0, 0
    for rim,c,fm in frame_rows:
        for v,x in c.items():
            C[v,:] = x
        bits = np.left_shift(np.uint8(1), C)
        def mask(v):
            return np.bitwise_or.reduce(bits[sorted(n[v])], axis=0)
        ok = np.ones(4096, dtype=bool)
        for v in range(9,15):
            ok &= pop[mask(v)] >= min(3,len(n[v]))
        contribution = [mask(v) for v in h]
        packed = np.zeros(4096, dtype=np.uint32)
        for k,m in enumerate(contribution):
            packed |= m.astype(np.uint32) << (4*k)
        num_states += np.unique(packed[ok]).size
        for m,f in zip(contribution, fm):
            ok &= pop[m | f] >= 3
        viable += int(ok.any())
        maps_here += int(ok.sum())
        rainbow = ok.copy()
        for a,b,d in faces:
            rainbow &= (C[a] != C[b]) & (C[b] != C[d]) & (C[d] != C[a])
        strong += int(rainbow.any())
        if rainbow.any() and (example is None or
            (word == 'OIOIOIOIOIO' and example[0] != word)):
            idx = int(np.flatnonzero(rainbow)[0])
            col = C[:,idx].tolist()
            fulln = adjacency(frame + [outer,h] + faces)
            counts = [len({col[u] for u in p}) for p in fulln]
            assert min(counts) >= 3
            example = (word, ''.join(map(str,col)), counts)
    unmarked[viable] += 1
    universal[strong] += 1
    num_maps += maps_here
    worst = min(worst, (maps_here,word)) if worst else (maps_here,word)
    if not strong:
        no_universal.append(word)
print("unmarked closing rim orbits -> bands", sorted(unmarked.items()))
print("unmarked distinct (normalized rim, six cap-neighbor masks), summed over bands", num_states)
print("unmarked closing normalized (rim,inner,hub) assignments", num_maps,
      "minimum per band", worst)
print("rim orbits with an unmarked closing map rainbow on ALL 16 cap faces -> bands",
      sorted(universal.items()))
print("bands still needing a mask-dependent certificate", len(no_universal),
      "first ten", no_universal[:10])
print("all-mask example (word, colors on 0..14, unmarked open-neighborhood counts)", example)
```
