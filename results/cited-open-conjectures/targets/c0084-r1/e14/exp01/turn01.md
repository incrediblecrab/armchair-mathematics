```python
from collections import Counter
from functools import cache, reduce
from math import gcd
import numpy as np

def word(s):
    return tuple(map(int, s))

def text(a):
    return ''.join(map(str, a))

J = word("01345")
L = word("1235")
X = word("32452132052")
Z = word("3242352132052")
W = word("252342152342152342152032")
O = (0,) * 6

# p = lambda - g(lambda), in simple-root coordinates. By default
# lambda = omega_2, whose stabilizer is precisely W_J.
def step(p, i, regular=False):
    n = sum(p) - p[2] if i == 2 else p[2]
    v = int(regular or i == 2) + n - p[i]
    return p[:i] + (v,) + p[i+1:]

def point(a, regular=False):
    p = O
    for i in reversed(a):
        p = step(p, i, regular)
    return p

def extend(A, i):
    return A | {step(p, i) for p in A}

Aw = {O}
for i in reversed(W):
    Aw = extend(Aw, i)
A = Aw
p = point(W)
asc = []
while True:
    i = next((i for i in L if step(p, i)[i] > p[i]), None)
    if i is None:
        break
    asc.append(i)
    p = step(p, i)
    A = extend(A, i)
UW = tuple(reversed(asc)) + W
assert p == point(UW)
assert all(step(v, i) in A for i in L for v in A)
print("U =", text(UW), "*", text(J), "length", len(UW)+5,
      "left ascents in execution order", asc,
      "cosets below w,U", len(Aw), len(A), flush=True)

P = sorted(A, key=lambda p: (sum(p), p))
idx = {p:k for k,p in enumerate(P)}
N = len(P)
go = np.array([[idx.get(step(p,i), N) for p in P] + [N] for i in range(6)],
              dtype=np.int32)
Xid, Zid, Wid, Uid = (idx[point(a)] for a in (X,Z,W,UW))
words = [()]
par = np.zeros(N, dtype=np.int32)
gen = np.zeros(N, dtype=np.int8)
for k in range(1,N):
    i = next(i for i in range(6) if go[i,k] < k)
    b = int(go[i,k])
    par[k], gen[k] = b, i
    words.append((i,) + words[b])
length = np.array(list(map(len, words)), dtype=np.int32)
assert all(length[k] == len(a) for k,a in zip((Xid,Zid,Wid,Uid),(X,Z,W,UW)))

# All lower reflection neighbors of a minimal representative are obtained
# by single deletions, not just the deletions yielding Bruhat covers.
# Project each deletion to its right coset. Lemma 6.1 says these endpoints
# are distinct and the full degree has five additional internal reflections.
D = np.full((N, len(UW)), N, dtype=np.int32)
for h in range(1, len(UW)+1):
    for i in range(6):
        ks = np.flatnonzero((length == h) & (gen == i))
        bs = par[ks]
        D[ks,0] = bs
        if h > 1:
            D[ks,1:h] = go[i, D[bs,:h-1]]
hi, col = np.nonzero(D != N)
lo = D[hi,col]
hi = hi.astype(np.int32)
del D, col
assert len(hi) == int(length.sum()) and np.all(length[lo] < length[hi])
order = np.lexsort((hi,lo))
lo_s, hi_s = lo[order], hi[order]
assert not np.any((lo_s[1:] == lo_s[:-1]) & (hi_s[1:] == hi_s[:-1]))
offset = np.r_[0, np.cumsum(np.bincount(lo_s, minlength=N))]
def up(k):
    return hi_s[offset[k]:offset[k+1]]

# Greedy reduced-subword test on minimal representatives. Passing to
# maximal representatives preserves and reflects order.
take = np.minimum(go, np.arange(N+1, dtype=np.int32)).tolist()
def above(k, a):
    for i in a:
        k = take[i][k]
        if k == 0:
            return True
    return k == 0
tops = [k for k,a in enumerate(words) if above(Wid,a)]
assert Wid in tops and Uid in tops
print("maximal tops w <= u <= U by full length:",
      sorted(Counter(int(length[k])+5 for k in tops).items()), flush=True)

def ideal(k):
    B = np.zeros(N+1, dtype=bool)
    B[0] = True
    for i in reversed(words[k]):
        B |= B[go[i]]
    return B

def degree(k, B):
    assert B[k]
    return 5 + int(length[k]) + int(B[up(k)].sum())

def form(a,b):
    return (2*sum(u*v for u,v in zip(a,b))
            - a[2]*(sum(b)-b[2]) - b[2]*(sum(a)-a[2]))

def root_image(a, j):
    v = tuple(int(i==j) for i in range(6))
    for i in reversed(a):
        n = sum(v)-v[2] if i==2 else v[2]
        v = v[:i] + (n-v[i],) + v[i+1:]
    return v

# For q=t*xW_J != xW_J, the actual t*x is maximal iff
# t*x_min sends every leaf simple root to a positive root.
leaf_images = [root_image(X,j) for j in J]
neighbors = []
for k in map(int, up(Xid)):
    diff = tuple(a-b for a,b in zip(P[k],P[Xid]))
    g = reduce(gcd,diff)
    beta = tuple(c//g for c in diff)
    assert min(beta) >= 0 and form(beta,beta)==2
    assert beta[2]-form(beta,P[Xid]) == g
    if all(min(c-form(v,beta)*b for c,b in zip(v,beta)) >= 0
           for v in leaf_images):
        neighbors.append((k,beta))
neighbors.sort(key=lambda t:(length[t[0]],t[1]))
old = next(k for k,b in neighbors if b == word("011101"))

def table(B):
    return [(b, int(length[k])+5, degree(k,B)) for k,b in neighbors if B[k]]

Bw = ideal(Wid)
assert set(np.flatnonzero(Bw)) == {idx[p] for p in Aw}
assert (degree(Xid,Bw),degree(Zid,Bw),degree(old,Bw)) == (29,30,30)
assert len(table(Bw)) == 8
BU = ideal(Uid)
assert BU[:N].all() and not BU[N]
assert degree(Xid,BU) == degree(old,BU)
print("degrees (x,old detector,z) at U:",
      tuple(degree(k,BU) for k in (Xid,old,Zid)), flush=True)
print("U upward maximal neighbors (left root, full length, full degree):",
      table(BU), flush=True)

# For any surviving top, count the individual vertices above x in each
# coset, including nonmaximal ones. For a minimal representative a and
# K subset J, x <= a*r_K iff x_min*r_(J\K) <= a, by stripping right
# descents. Regular rho coordinates distinguish full group elements.
seeds = [point(X+tuple(j for bit,j in enumerate(J) if not (m>>bit & 1)),True)
         for m in range(32)]
@cache
def strip(v,i):
    b = step(v,i,True)
    return b if b[i] < v[i] else v

@cache
def multiplicity(k):
    count = 0
    for v in seeds:
        for i in words[k]:
            if v == O:
                break
            v = strip(v,i)
        count += v == O
    return count

def subword(a,b):
    v = point(a,True)
    keep = []
    for pos,i in enumerate(b,1):
        v1 = strip(v,i)
        if v1 != v:
            keep.append(pos)
            v = v1
    assert v == O and len(keep)==len(a)
    assert point(tuple(b[j-1] for j in keep),True)==point(a,True)
    return keep

hist = Counter()
outcomes = Counter()
detcounts = Counter()
survivals = []
hits = []
example = None
above_x = None
for k in [Uid] + sorted(set(tops)-{Uid,Wid}, key=lambda k:(length[k],words[k])):
    B = BU if k==Uid else ideal(k)
    h = int(length[k])+5
    dx = degree(Xid,B)
    hist[h,dx-h] += 1
    assert dx >= h and B[Zid] and B[old]
    if dx != h:
        outcomes["positive start"] += 1
        continue
    tab = table(B)
    assert all(d >= h for _,_,d in tab)
    detectors = [(b,l,d) for b,l,d in tab if d>h]
    detcounts[len(detectors)] += 1
    if detectors:
        outcomes["neutral start with maximal detector"] += 1
        if example is None:
            example = (text(words[k]+J), h, degree(Zid,B), tab)
        continue
    dz = degree(Zid,B)
    if above_x is None:
        above_x = np.array([above(Xid,a) for a in words])
    qs = np.flatnonzero(B[:N] & above_x)
    deg = 5 + length + np.bincount(lo[B[hi]], minlength=N)
    assert deg[Zid]==dz and np.all(deg[qs]>=h)
    counts = np.array([multiplicity(int(q)) for q in qs], dtype=np.int32)
    assert np.all(counts>0)
    positive = qs[deg[qs]>h]
    nvertices = int(counts.sum())
    npositive = int(counts[deg[qs]>h].sum())
    survivals.append((text(words[k]+J), h, dz, len(qs), nvertices, npositive))
    if npositive == 0:
        outcomes["neutral throughout full interval"] += 1
        continue
    outcomes["counterexample"] += 1
    q = Zid if dz>h else int(positive[0])
    a, b, c = X+J, words[q]+J, words[k]+J
    hits.append(dict(x=text(a), witness=text(b), top=text(c), lengths=(len(a),len(b),len(c)),
                     degrees=(dx,int(deg[q])), x_in_witness=subword(a,b),
                     witness_in_top=subword(b,c), maximal_neighbor_table=tab))

print("w < u <= U: (top length, start defect) -> count", sorted(hist.items()))
print("outcomes", dict(outcomes), "detector counts among neutral starts", sorted(detcounts.items()))
print("first neutral detected example (top, length, z degree, complete table)", example)
print("survivors (top, length, z degree, cosets above x, full vertices, positive full vertices)",
      survivals)
print("certified hits", len(hits), hits[:1])
```
