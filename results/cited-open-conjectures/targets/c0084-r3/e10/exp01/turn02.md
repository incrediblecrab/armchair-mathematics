```python
from itertools import permutations, combinations
from collections import Counter

w = (6, 4, -9, 9)
x = (3, 2, 1, 4)
z = (3, 0, 1, 6)
B = max(w)
pairs = list(combinations(range(4), 2))

def length(u):
    return sum(abs((u[j] - u[i]) // 4) for i, j in pairs)

def maximal(u):
    return u[0] > u[1] > u[2]

def rank(u, p, q):
    return sum(max(0, (v - 4*(j > p) - q)//4 + 1)
               for j, v in enumerate(u, 1))

# r_u(4,B+1)=0 is necessary for u <= w, hence each entry is <= B.
# Fixed window sum then bounds each entry below by 10-3B.
# For p=1,...,4 the last values in the four prefix strings are >=10-3B-4.
# Below this threshold lowering q by 1 adds exactly 1 (distinct residues);
# above B all ranks vanish. Simultaneous period four handles every other p.
queries = [(p, q) for p in range(1, 5) for q in range(10-3*B-4, B+1)]
def profile(u):
    return tuple(rank(u, p, q) for p, q in queries)

def leq_profile(a, b):
    return all(i <= j for i, j in zip(a, b))

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i, k-1):
                yield (i,) + tail

rw = profile(w)
I = {}
for r in permutations((1, 2, 3, 4)):
    cap = tuple((B-v)//4 for v in r)
    for slack in compositions(sum(cap), 4):
        u = tuple(v+4*(c-s) for v, c, s in zip(r, cap, slack))
        ru = profile(u)
        if leq_profile(ru, rw):
            I[u] = ru

def swap(u, i, j, k):
    v = list(u)
    v[i], v[j] = u[j]+4*k, u[i]-4*k
    return tuple(v)

def neighbors(u):
    for i, j in pairs:
        # Both swapped entries must be <= B; this bounds k in both directions.
        for k in range(-((B-u[i])//4), (B-u[j])//4+1):
            v = swap(u, i, j, k)
            if v in I:
                yield (i+1, j+1, k), v

adj = {u: list(neighbors(u)) for u in I}
deg = {u: len(edges) for u, edges in adj.items()}
L = length(w)
for u, edges in adj.items():
    assert len({v for _, v in edges}) == deg[u]
    assert sum(length(v) < length(u) for _, v in edges) == length(u)
    assert deg[u] >= L

up = [(label, v) for label, v in adj[x] if length(v) > length(x)]
eligible = [v for _, v in up if maximal(v)]
assert maximal(x) and maximal(w) and x in I and z in I
assert leq_profile(I[x], I[z]) and x != z and swap(x, 1, 3, -1) == z
assert deg[x] == L < deg[z] and all(deg[v] == L for v in eligible)
print("length(w), |I_w|, |[x,w]|:", L, len(I), sum(leq_profile(I[x], p) for p in I.values()))
print("All upward neighbors of x: (i,j,k), window, length, degree, J-maximal")
for label, v in up:
    print(label, v, length(v), deg[v], maximal(v))
print("Degree certificate by residue pairs (12,13,14,23,24,34):")
for u in [x, z] + eligible:
    c = Counter((i,j) for (i,j,k), v in adj[u])
    print(u, [c[i+1,j+1] for i,j in pairs], "degree", deg[u])
```
