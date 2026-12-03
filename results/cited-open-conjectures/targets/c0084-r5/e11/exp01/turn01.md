```python
import itertools as it
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

# Window convention: u(i) is the signed index of u(e_i).
# s1,...,s7 swap adjacent coordinates; s8 swaps and negates coordinates 7,8.
identity = tuple(range(1, 9))
C = (2, 4, 6)
K = (1, 3, 5, 7, 8)
cmask = sum(1 << (j-1) for j in C)
labels = [(i, j, h) for i in identity for j in range(i+1, 9) for h in (1, -1)]
simple = [labels.index((j, j+1, 1)) for j in range(1, 8)] + [labels.index((7, 8, -1))]
def rk(v):
    return np.where(v > 0, v, 17+v)

# Enumerate W^K by choosing the absolute indices in four unordered pairs,
# then the signs of the first six images. Minimality fixes the pair orders
# and the last two signs (including the even-sign condition).
pairs = np.array([p for p in it.permutations(identity)
                  if all(p[i] < p[i+1] for i in (0, 2, 4, 6))], dtype=np.int8)
signs = np.array(list(it.product((1, -1), repeat=6)), dtype=np.int8)
U = np.repeat(pairs[:, None, :], 64, axis=1)
U[:, :, :6] *= signs
U[:, :, 7] *= np.prod(signs, axis=1).astype(np.int8)
U = U.reshape(-1, 8)
for i in (0, 2, 4):
    swap = rk(U[:, i]) > rk(U[:, i+1])
    U[swap, i:i+2] = U[swap, i:i+2][:, ::-1]
N = len(U)
ids = np.arange(N, dtype=np.int32)
assert N == 161280

# The weight (3,3,2,2,1,1,0,0) identifies the coset, not the actual product.
weight = np.zeros((N, 8), dtype=np.int32)
weight[ids[:, None], abs(U)-1] = np.sign(U) * np.array([3,3,2,2,1,1,0,0])
powers = 7**np.arange(8, dtype=np.int32)
keys = (weight+3) @ powers
lookup = np.full(7**8, -1, dtype=np.int32)
lookup[keys] = ids
assert np.array_equal(lookup[keys], ids)

pos, neg = rk(U), rk(-U)
L = np.zeros(N, dtype=np.int16)
dr = np.zeros(N, dtype=np.int16)
for i in range(8):
    for j in range(i+1, 8):
        L += (pos[:, i] > pos[:, j]).astype(np.int16)
        L += (pos[:, i] > neg[:, j]).astype(np.int16)
for j in range(7):
    dr |= (pos[:, j] > pos[:, j+1]).astype(np.int16) << j
dr |= (pos[:, 6] > neg[:, 7]).astype(np.int16) << 7
assert not np.any(dr & (255 ^ cmask))
e = int(np.flatnonzero(L == 0).item())
levels = [ids[L == k] for k in range(int(L.max())+1)]
assert tuple(U[e]) == identity and len(levels) == 52

# P[r,u] is the projected product. actual[r,u] tests right descents on ru ITSELF.
P = np.empty((56, N), dtype=np.int32)
actual = np.empty((56, N), dtype=bool)
for r, (i, j, h) in enumerate(labels):
    f, g = weight[:, i-1], weight[:, j-1]
    P[r] = lookup[keys + (h*g-f)*powers[i-1] + (h*f-g)*powers[j-1]]
    assert P[r].min() >= 0 and np.array_equal(P[r, P[r]], ids)
    act = np.arange(-8, 9, dtype=np.int8)
    for sg in (-1, 1):
        act[8+sg*i], act[8+sg*j] = sg*h*j, sg*h*i
    V = act[8+U]
    R = rk(V)
    actual[r] = ((R[:, 0] < R[:, 1]) & (R[:, 2] < R[:, 3]) &
                 (R[:, 4] < R[:, 5]) & (R[:, 6] < R[:, 7]) &
                 (R[:, 6] < rk(-V[:, 7])))
    assert np.array_equal(actual[r], np.all(V == U[P[r]], axis=1))
del weight, lookup, V, R, pos, neg

S = P[simple]
def element(word):
    u = e
    for j in reversed(word):
        u = int(S[j-1, u])
    return u
a0 = element((2,3,2,4,6))
a1 = element((5,2,3,2,4,6))
assert (L[a0], L[a1], dr[a0], dr[a1]) == (5, 6, cmask, cmask)
tops = [a0, a1] + [int(u) for u in ids[(L <= 6) & (dr == cmask)] if u not in (a0,a1)]
print("quotient size, tops by length:", N, sorted(Counter(map(int,L[tops])).items()), flush=True)

# Choose a reduced word s * parent[u] for each u. Compute a <= u by
# subword recursion: a <= s*p iff min(a,s*a) <= p when l(s*p)=l(p)+1.
step = np.argmax(L[S] < L[None, :], axis=0)
parent = S[step, ids]
assert np.all(L[parent[ids != e]] == L[ids[ids != e]]-1)
def word(u):
    out = ""
    while u != e:
        out += str(int(step[u])+1)
        u = parent[u]
    return out

states = set(tops) | {e}
todo = list(states)
while todo:
    u = todo.pop()
    for v in S[:, u]:
        if L[v] < L[u] and int(v) not in states:
            todo.append(int(v))
            states.add(int(v))
states = np.array(sorted(states), dtype=np.int32)
index = {int(u): i for i,u in enumerate(states)}
take = [index[u] for u in tops]
go = np.array([[index[int(v if L[v] < L[u] else u)] for u,v in zip(states, S[j,states])]
               for j in range(8)], dtype=np.int32)
loc = np.empty(N, dtype=np.int32)
inside = np.empty((len(tops), N), dtype=bool)
prev = (states == e)[:,None]
loc[e] = 0
inside[:,[e]] = prev[take]
for layer in levels[1:]:
    loc[layer] = np.arange(len(layer))
    curr = np.empty((len(states), len(layer)), dtype=bool)
    for j in range(8):
        cols = np.flatnonzero(step[layer] == j)
        curr[:, cols] = prev[go[j,:,None], loc[parent[layer[cols]]][None,:]]
    inside[:, layer] = curr[take]
    prev = curr
assert not np.any(inside[1] & ~inside[0])

# An independent certificate routine works directly on x,w, with no quotient
# or w0 dualization. It uses right descents to strip a reduced word of w.
def rank0(t):
    return t if t > 0 else 17+t
def descent(p, j):
    return rank0(p[j-1]) > rank0(p[j] if j < 8 else -p[7]) if j < 8 else rank0(p[6]) > rank0(-p[7])
def right(p, j):
    p = list(p)
    i = j-1 if j < 8 else 6
    h = 1 if j < 8 else -1
    p[i], p[i+1] = h*p[i+1], h*p[i]
    return tuple(p)
@lru_cache(maxsize=4096)
def strip(p):
    for j in identity:
        if descent(p, j):
            return (j,) + strip(right(p,j))
    assert p == identity
    return ()
def below(p, v):
    for j in strip(v):
        if descent(p,j):
            p = right(p,j)
    return p == identity
def reflect(p, lab):
    i,j,h = lab
    return tuple((1 if k > 0 else -1)*h*(j if abs(k)==i else i)
                 if abs(k) in (i,j) else k for k in p)
def degree(p,w):
    return sum(below(reflect(p,lab),w) for lab in labels)
def minus(u):
    return tuple(-int(t) for t in U[u])
def certificate(a,u,v,B,q):
    x,z,w = minus(u),minus(v),minus(a)
    assert below(x,z) and below(z,w)
    assert all(descent(p,j) for p in (x,z,w) for j in K)
    lw = len(strip(w))
    dx,dz = degree(x,w),degree(z,w)
    assert dx == lw+q[u] and dz == lw+q[v] and dx == lw < dz
    neighbors = []
    for r,lab in enumerate(labels):
        y = reflect(x,lab)
        eligible = below(x,y) and below(y,w) and all(descent(y,j) for j in K)
        p = P[r,u]
        assert eligible == bool(actual[r,u] and B[p] and L[p]<L[u])
        if eligible:
            d = degree(y,w)
            assert d == lw+q[p]
            neighbors.append((lab,d,len(strip(y))-len(strip(x))))
    return dict(a_word=word(a),x=x,z=z,w=w,length_w=lw,degree_x=dx,degree_z=dz,
                eligible_root_degree_jump=neighbors)

def hits(us,B,q):
    p = P[:,us]
    ok = actual[:,us] & B[p] & (L[p] < L[us])
    return p,ok,ok & (q[p] > 0)

def freq(values):
    return dict(sorted(Counter(map(int,values)).items()))

totals = defaultdict(Counter)
survivors, covers = Counter(), Counter()
named = []
failed = 0
for k,a in enumerate(tops):
    B = inside[k]
    # Since a is minimal, a<=ru iff a<=(ru)^K. All 56 labels count here.
    q = B[P].sum(axis=0,dtype=np.int16) - (56-int(L[a]))
    assert B[a] and q[a] == 0 and np.min(q[B]) == 0
    neutral = B & (q == 0)
    # Records an actual positive v <= u above a. By degree constancy on
    # right cosets, restricting witnesses to quotient representatives is exact.
    witness = np.where(B & (q>0), ids, -1).astype(np.int32)
    for layer in levels[1:]:
        us = layer[neutral[layer]]
        if not len(us):
            continue
        p = P[:,us]
        cv = actual[:,us] & (L[p] == L[us]-1)
        witness[us] = np.max(np.where(cv,witness[p],-1),axis=0)
    decisive = ids[neutral & (witness >= 0)]
    p,ok,hit = hits(decisive,B,q)
    nh = hit.sum(axis=0)
    nc = (hit & (L[p] == L[decisive]-1)).sum(axis=0)
    bad = decisive[nh == 0]
    row = dict(tops=1,comparable=int(B.sum()),neutral=int(neutral.sum()),
               decisive=len(decisive),no_survivor=len(bad),no_positive_cover=int((nc==0).sum()))
    totals[int(L[a])].update(row)
    survivors.update(map(int,nh))
    covers.update(map(int,nc))
    if k < 2:
        named.append((B,q,witness))
        print("NAMED",k,"a",tuple(map(int,U[a])),row,"E_hist",freq(int(L[a])-q[B]),
              "positive_product_hist",freq(nh),"positive_cover_hist",freq(nc),flush=True)
    if len(bad) and failed == 0:
        u = int(bad[0])
        print("COUNTEREXAMPLE",certificate(a,u,int(witness[u]),B,q),flush=True)
    failed += len(bad)
print("TOTALS BY LENGTH", {k:dict(v) for k,v in sorted(totals.items())})
print("ALL decisive positive-product histogram",dict(sorted(survivors.items())),
      "positive-cover histogram",dict(sorted(covers.items())),"failures",failed)

B0,q0,v0 = named[0]
B1,q1,v1 = named[1]
common = ids[B1 & (q0==0) & (q1==0)]
print("a0-neutral bases still comparable at a1: new defect histogram",freq(q1[B1 & (q0==0)]))
print("common neutral, witness(old,new)",
      dict(Counter(zip(map(bool,v0[common]>=0),map(bool,v1[common]>=0)))))
us = common[v0[common]>=0]
p,ok0,h0 = hits(us,B0,q0)
_,ok1,h1 = hits(us,B1,q1)
lost_bound = (h0 & ~B1[p]).sum(axis=0)
neutralized = (h0 & B1[p] & (q1[p]==0)).sum(axis=0)
kept = (h0 & h1).sum(axis=0)
gained = (~h0 & h1).sum(axis=0)
print("old decisive/common neutral: (old hits removed by bound, neutralized, stayed positive, new hits, new witness): counts",
      dict(sorted(Counter(zip(map(int,lost_bound),map(int,neutralized),map(int,kept),
                              map(int,gained),map(bool,v1[us]>=0))).items())))
if len(us) and not failed:
    pool = np.flatnonzero(v1[us]>=0)
    if len(pool):
        i = min(pool,key=lambda i:(int(kept[i])!=0,-int(neutralized[i]),
                                   int(h1[:,i].sum()),int(ok1[:,i].sum()),int(L[us[i]]),int(us[i])))
        u = int(us[i])
        print("PAIRED CERTIFICATE OLD",certificate(a0,u,int(v0[u]),B0,q0))
        print("PAIRED CERTIFICATE NEW",certificate(a1,u,int(v1[u]),B1,q1))
```

