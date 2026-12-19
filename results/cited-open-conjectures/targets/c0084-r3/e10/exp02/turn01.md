```python
import numpy as np
from collections import Counter

A = 2*np.eye(7, dtype=int)
for i,j in [(0,1),(1,2),(2,3),(3,4),(4,5),(2,6)]:
    A[i,j] = A[j,i] = -1
E = np.eye(7, dtype=int)
roots = set(map(tuple, E))
todo = list(roots)
while todo:
    v = np.array(todo.pop())
    for i,c in enumerate(A @ v):
        u = v.copy()
        u[i] -= c
        a = tuple(u)
        if a not in roots:
            roots.add(a)
            todo.append(a)
P = sorted(a for a in roots if min(a) >= 0)
m = len(P)
assert (m,len(roots)) == (63,126)
V = np.array(P + [tuple(-np.array(a)) for a in P])
rid = {tuple(a):i for i,a in enumerate(V)}
S = np.array([rid[tuple(a)] for a in E])
J = S[2:]
R = np.array([[rid[tuple(b)] for b in V - ((V @ A @ a)[:,None]*a)]
              for a in V[:m]], dtype=np.intp)

theta = (2,3,4,3,2,1,2)
base = (rid[theta], int(S[0])+m)
flags = [base]
fid = {base:0}
parent = [None]
rank = [0]
for p,(a,b) in enumerate(flags):
    for i,s in enumerate(S):
        f = (int(R[s,a]), int(R[s,b]))
        if f not in fid:
            fid[f] = len(flags)
            flags.append(f)
            parent.append((p,i))
            rank.append(rank[p]+1)
n = len(flags)
assert n == 4032
F = np.array(flags)
index = np.full((2*m,2*m), -1, dtype=np.intp)
index[F[:,0],F[:,1]] = np.arange(n)
D = index[R[:,F[:,0]], R[:,F[:,1]]].T.copy()
assert D.min() >= 0
assert np.all((D == np.arange(n)[:,None]).sum(1) == 15)
assert all(len(set(row)) == 49 for row in D)

# X[x] gives the images of all positive roots under the actual maximal lift.
chain = [6,2,3,4,5]  # 7-3-4-5-6, zero-based
tail = [i for k in range(1,6) for i in reversed(chain[:k])]
X = np.empty((n,m), dtype=np.intp)
g = np.arange(m)
for i in reversed(tail):
    g = R[S[i],g]
X[0] = g
for x in range(1,n):
    p,i = parent[x]
    X[x] = R[S[i],X[p]]
L = (X >= m).sum(1)
assert np.array_equal(L,np.array(rank)+15) and L.max() == 63
assert np.all(X[:,J] >= m)

actual_up = np.empty_like(D, dtype=bool)
maximal = np.empty_like(actual_up)
ndown = np.zeros(n, dtype=int)
for t in range(m):
    tx = R[t,X]
    lt = (tx >= m).sum(1)
    actual_up[:,t] = lt > L
    ndown += lt < L
    maximal[:,t] = np.all(tx[:,J] >= m, axis=1)
    assert np.array_equal(maximal[:,t], lt == L[D[:,t]])
assert np.array_equal(ndown,L)
assert np.array_equal(actual_up,L[D] > L[:,None])

bit = [1 << x for x in range(n)]
def mask(xs):
    return sum(bit[int(x)] for x in xs)
def members(k):
    while k:
        b = k & -k
        yield b.bit_length()-1
        k ^= b

eligible = []
allup = []
covers_up = []
ideal = []
for x,row in enumerate(D):
    up = actual_up[x]
    eligible.append(mask(row[up & maximal[x]]))
    allup.append(mask(row[up]))
    covers_up.append(mask(row[up & maximal[x] & (L[row] == L[x]+1)]))
    k = bit[x]
    for v in row[L[row] == L[x]-1]:
        k |= ideal[v]
    ideal.append(k)

# Independent subword check of every cover-generated ideal: for w=s_i p,
# project [e,w]=[e,p] union s_i[e,p] to flags.
def unpack(k):
    return np.unpackbits(np.frombuffer(k.to_bytes((n+7)//8,'little'),np.uint8),
                         bitorder='little',count=n).astype(bool)
inside = np.array([unpack(k) for k in ideal])
for w in range(1,n):
    p,i = parent[w]
    assert np.array_equal(inside[w], inside[p] | inside[p,D[:,S[i]]])

hist = Counter()
cover_hist = Counter()
best = None
positive_pairs = needed_tops = with_blockage = 0
for w,I in enumerate(inside):
    xs = np.flatnonzero(I)
    deg = I[D[xs]].sum(1, dtype=np.int16)  # all 63 labels, including 15 fixed
    assert np.all(deg >= L[w]) and deg[-1] == L[w]
    zs = xs[deg > L[w]]
    positive_pairs += len(zs)
    pos = mask(zs)
    below = 0
    for z in zs:
        below |= ideal[z]  # propagate positives down the quotient cover closure
    need = below & ~pos
    needed_tops += bool(need)
    for x in members(need):
        detectors = eligible[x] & pos
        h = detectors.bit_count()
        blocked = ((allup[x] & pos) & ~eligible[x]).bit_count()
        hist[h] += 1
        cover_hist[(covers_up[x] & pos).bit_count()] += 1
        with_blockage += blocked > 0
        key = (h,-blocked,int(L[w]),int(L[x]),w,x)
        if best is None or key < best[0]:
            z = next(int(z) for z in zs if ideal[z] & bit[x])
            best = (key,z)

print("tops, comparable (x,w), positive bottoms:",
      n, int(inside.sum()), positive_pairs)
print("zero bottoms with propagated witness: pairs, distinct tops, pairs with blocked positive:",
      sum(hist.values()), needed_tops, with_blockage)
print("eligible positive detector histogram (count : pairs):", sorted(hist.items()))
print("eligible positive cover histogram (count : pairs):", sorted(cover_hist.items()))

def word(x):
    out = []
    while x:
        x,i = parent[x]
        out.append(i)
    return out + tail
def digits(seq):
    return ''.join(str(i+1) for i in seq)

if best is not None:
    (h,minusblocked,_,_,w,x),z = best
    ww = word(w)
    # Certificate independent of flag-ideal membership: greedy subword test
    # in W itself, stripping left descents from the tested root permutation.
    def le_top(g):
        for i in ww:
            if S[i]+m in g:
                g = R[S[i],g]
        return not np.any(g >= m)
    def degree(g):
        return sum(le_top(R[t,g]) for t in range(m))
    def rootlabel(t):
        return ''.join(map(str,P[t]))
    print("minimum-detector case (prefer most blocked):",
          "x =",digits(word(x)), "w =",digits(ww), "positive z =",digits(word(z)))
    print("lengths x,z,w:", tuple(map(int,L[[x,z,w]])),
          "direct degrees x,z:",degree(X[x]),degree(X[z]))
    assert degree(X[x]) == L[w] < degree(X[z])
    rows = []
    blocked_rows = []
    fullup = 0
    for t in range(m):
        y = R[t,X[x]]
        ly = int((y >= m).sum())
        if ly <= L[x] or not le_top(y):
            continue
        fullup += 1
        dy = degree(y)
        if np.all(y[J] >= m):
            rows.append((rootlabel(t),ly,dy))
        elif dy > L[w]:
            blocked_rows.append((rootlabel(t),ly,dy))
    assert fullup == L[w]-L[x]
    assert sum(dy > L[w] for _,_,dy in rows) == h
    assert len(blocked_rows) == -minusblocked
    print("all upward images in interval:",fullup)
    print("all eligible (left root coefficients, actual length, full degree):",rows)
    print("blocked positive images (same columns):",blocked_rows)
```
