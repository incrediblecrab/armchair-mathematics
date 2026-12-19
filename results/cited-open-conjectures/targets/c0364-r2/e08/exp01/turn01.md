```python
from itertools import product, permutations
from collections import defaultdict, Counter
import numpy as np

def geometry(n):
    edges = defaultdict(list)
    def triangle(a, b, c):
        for p, q, r in ((a,b,c), (b,c,a), (c,a,b)):
            edges[tuple(sorted((p,q)))].append(r)
    for i in range(n):
        for j in range(n-i):
            triangle((i,j), (i+1,j), (i,j+1))
            if i+j+2 <= n:
                triangle((i+1,j), (i,j+1), (i+1,j+1))
    return [(e, tuple(sorted(o))) for e,o in sorted(edges.items()) if len(o)==2]

R = geometry(4)
V = [(i,j) for i in range(1,4) for j in range(1,4-i)]
A = np.array([[int(v in e)-int(v in o) for v in V] for e,o in R], dtype=int)
assert A.shape == (18,3)
moves = sorted((v for v in product(range(-3,4), repeat=3) if any(v)),
               key=lambda v: (sum(map(abs,v)), v))
demands = np.maximum(0, -np.array(moves) @ A.T)
stride = int(demands.max())+1

def encode(d):
    return sum(((1 << int(t))-1) << (i*stride) for i,t in enumerate(d))

def decode(x):
    return tuple(((x >> (i*stride)) & ((1<<stride)-1)).bit_count()
                 for i in range(len(R)))

def minimal(xs):
    ans = []
    for x in sorted(set(xs), key=lambda x:(x.bit_count(), x)):
        if not any((y & x)==y for y in ans):
            ans.append(x)
    return ans

# D[k] is the antichain of simultaneous requirements for k DISTINCT
# nonzero moves, in addition to the anchor itself.
D = [[0], [], [], []]
for row in demands:
    x = encode(row)
    for k in (3,2,1):
        D[k] = minimal(D[k] + [y|x for y in D[k-1]])
print("minimal requirements for >=2, >=3, >=4 hives:", [len(d) for d in D[1:]], flush=True)

three = list(map(decode,D[2]))
four = sorted(map(decode,D[3]), key=lambda d:(sum(t>0 for t in d),sum(d),d))
INF = 99
eq = [defaultdict(int) for _ in R]
gt = [defaultdict(int) for _ in R]
for k,d in enumerate(four):
    for i,t in enumerate(d):
        eq[i][t] |= 1<<k
        for c in range(t):
            gt[i][c] |= 1<<k

def maximal(u, processed):
    once = twice = 0
    finite = [(i,c) for i,c in enumerate(u) if c!=INF]
    for i,c in finite:
        b = gt[i][c]
        twice |= once & b
        once |= b
    unique = processed & once & ~twice
    return all(unique & eq[i][c+1] for i,c in finite)

boxes = {(INF,)*len(R)}
for k,d in enumerate(four):
    supp = [(i,t) for i,t in enumerate(d) if t]
    new = set()
    processed = (1<<(k+1))-1
    for u in boxes:
        if any(u[i]<t for i,t in supp):
            new.add(u)
        else:
            for i,t in supp:
                w = u[:i] + (t-1,) + u[i+1:]
                if w not in new and maximal(w, processed):
                    new.add(w)
    boxes = new

# Keep ALL maximal boxes for the coverage artifact. The finite move search
# alone does not license discarding a box just because it misses D[2].
def permuted_edge(e,p):
    def f(v):
        b = (v[0],v[1],4-sum(v))
        return (b[p[0]],b[p[1]])
    return tuple(sorted(map(f,e)))

ix = {e:i for i,(e,o) in enumerate(R)}
actions = [[ix[permuted_edge(e,p)] for e,o in R] for p in permutations(range(3))]
def canon(u):
    return min(tuple(u[i] for i in act) for act in actions)

reps = sorted({canon(u) for u in boxes})
assert all(tuple(u[i] for i in act) in boxes for u in reps for act in actions)
def allows_three(u):
    return any(all(a<=b for a,b in zip(d,u)) for d in three)
active = np.array([allows_three(u) for u in reps], dtype=bool)
print("maximal boxes / symmetry representatives:", len(boxes), len(reps))
print("representatives admitting a known three-hive requirement:", int(active.sum()))
print("finite cap histogram:", sorted(Counter(c for u in reps for c in u if c!=INF).items()))
print("edge order:", [e for e,o in R])
np.savez_compressed("ktt_width4_m3_boxes_v1.npz",
                    reps=np.array(reps,dtype=np.int16), active=active,
                    edges=np.array([e for e,o in R]), opposite=np.array([o for e,o in R]),
                    three=np.array(three), four=np.array(four), inf=INF)
```
