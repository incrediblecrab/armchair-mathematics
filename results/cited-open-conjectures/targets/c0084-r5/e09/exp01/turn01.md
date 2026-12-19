```python
import itertools as it
from collections import Counter
from functools import lru_cache
import numpy as np

# u is encoded by u*lambda. The stabilizer of lambda is exactly W_K.
lam = (3, 3, 2, 1, 1, 1, 0, 0)
patterns = sorted(set(it.permutations(lam)))
signs = np.array(list(it.product((1, -1), repeat=6)), dtype=np.int32)
B = np.repeat(np.array(patterns, dtype=np.int32), 64, axis=0)
for k, pat in enumerate(patterns):
    block = B[64*k:64*k+64]
    block[:, np.nonzero(pat)[0]] *= signs
N = len(B)
powers = 7**np.arange(8, dtype=np.int32)
codes = (B+3) @ powers
index = np.full(7**8, -1, dtype=np.int32)
index[codes] = np.arange(N)
assert len(np.unique(codes)) == N == 107520

# h=1 labels e_i-e_j; h=-1 labels e_i+e_j. adj stores PRODUCT COSETS.
labels = [(i,j,h) for i,j in it.combinations(range(8),2) for h in (1,-1)]
adj = np.empty((N,56), dtype=np.int32)
length = np.zeros(N, dtype=np.int16)
for k,(i,j,h) in enumerate(labels):
    p, q = B[:,i], B[:,j]
    adj[:,k] = index[codes + (h*q-p)*powers[i] + (h*p-q)*powers[j]]
    length += (p-h*q < 0)  # positive roots with negative pairing against u*lambda
assert adj.min() >= 0
ids = np.arange(N, dtype=np.int32)
assert all(np.array_equal(adj[adj[:,k],k], ids) for k in range(56))
layers = [ids[length == d] for d in range(int(length.max())+1)]

# Distinct reflected cosets are comparable by order-preserving projection.
# Conversely every Bruhat chain projects to a path of such edges after removing
# repetitions. Thus this closure is the exact upper Bruhat closure of the seeds.
def upper_witness(seed):
    witness = np.where(seed, ids, np.int32(-1))
    for d, layer in enumerate(layers):
        rows = layer[witness[layer] < 0]
        nb = adj[rows]
        witness[rows] = np.where(length[nb] < d, witness[nb], -1).max(axis=1)
    return witness

a_window = (1,4,3,2,5,7,6,8)  # s2 s3 s2 s6
a_weight = np.zeros(8, dtype=np.int32)
for p, val in zip(a_window, lam):
    a_weight[p-1] = val
a = int(index[(a_weight+3) @ powers])
assert length[a] == 4
above = upper_witness(ids == a) >= 0
# a is K-minimal, so a <= r*u iff a <= (r*u)^K, including nonminimal products.
E = (~above[adj]).sum(axis=1)
assert E[a] == 4 and np.all(E[above] <= 4)
positive = above & (E < 4)
witness = upper_witness(positive)
zero = above & (E == 4)
decisive = ids[zero & (witness >= 0)]

# Detect the obstruction that all three generators occur but a is not below.
full_support = np.ones(N, dtype=bool)
for cut, threshold in ((2,3),(3,2),(6,1)):
    full_support &= ~np.all(B[:,:cut] >= threshold, axis=1)
assert not np.any(above & ~full_support)
braid_only = full_support & ~above

@lru_cache(None)
def window(v):
    b = B[v].tolist()
    out = []
    for val in (3,2,1):
        block = [(i+1 if t>0 else -i-1) for i,t in enumerate(b) if abs(t)==val]
        out.extend(sorted(block, key=lambda p: p if p>0 else 17+p))
    tail = [i+1 for i,t in enumerate(b) if t==0]
    if sum(p<0 for p in out) % 2:
        tail[-1] *= -1
    return tuple(out+tail)

def reflect(u,i,j,h):
    i, j = i+1, j+1
    return tuple((1 if p>0 else -1) *
                 (h*j if abs(p)==i else h*i if abs(p)==j else abs(p)) for p in u)

def label(k):
    i,j,h = labels[k]
    return f"e{i+1}{'-' if h==1 else '+'}e{j+1}"

assert window(a) == a_window
survivors, covers, braid_escapes = Counter(), Counter(), Counter()
example_key, example = None, None
for u in decisive:
    U = window(u)
    eligible = []
    for k,v in enumerate(adj[u]):
        if not above[v] or length[v] >= length[u]:
            continue
        actual = reflect(U,*labels[k])
        if actual == window(v):  # never count a replacement by its coset minimum
            eligible.append((label(k), actual, int(56-E[v]), int(length[u]-length[v])))
    count = sum(deg>52 for _,_,deg,_ in eligible)
    survivors[count] += 1
    covers[sum(deg>52 and drop==1 for _,_,deg,drop in eligible)] += 1
    braid_escapes[int(braid_only[adj[u]].sum())] += 1
    key = (count, int(length[u]), U)
    if example_key is None or key < example_key:
        example_key = key
        v = witness[u]
        example = dict(u=U, u_length=int(length[u]), u_degree=int(56-E[u]),
                       escapes=[label(k) for k,t in enumerate(adj[u]) if not above[t]],
                       witness=window(v), witness_length=int(length[v]),
                       witness_degree=int(56-E[v]),
                       eligible_label_product_degree_lengthdrop=eligible)

print("quotient_size", N, "comparable_bases", int(above.sum()), "length_w", 52)
print("E_histogram", sorted(Counter(E[above].tolist()).items()))
print("zero_bases", int(zero.sum()), "decisive", len(decisive))
print("positive_eligible_product_histogram", sorted(survivors.items()))
print("positive_eligible_cover_histogram", sorted(covers.items()))
print("full_cut_support_but_not_above_a", int(braid_only.sum()))
print("full_support_escape_count_histogram_at_decisive_bases", sorted(braid_escapes.items()))
print("failure_if_zero_survivors_else_tight_example", example)
```
