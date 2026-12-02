```python
import numpy as np
from collections import Counter

# Independent check in the original coordinates: build [e,w] and count
# all 36 reflection neighbors directly. Include proper-support b so that
# the D4/D5 subdiagram possibility is not left open for these same tops.
adj = ((1,), (0,2), (1,3,5), (2,4), (3,), (2,))
def step(h,i):
    g = list(h)
    g[i] = -h[i]
    for j in adj[i]:
        g[j] += h[i]
    return tuple(g)

H = [(1,)*6]
idx = {H[0]: 0}
parent, last, length, support = [-1], [-1], [0], [0]
for p,h in enumerate(H):
    for i,t in enumerate(h):
        if t <= 0:
            continue
        g = step(h,i)
        if g not in idx:
            idx[g] = len(H)
            H.append(g)
            parent.append(p)
            last.append(i)
            length.append(length[p]+1)
            support.append(support[p] | (1 << i))

N = len(H)
S = np.array([[idx[step(h,i)] for i in range(6)] for h in H], dtype=np.int32)
dr = np.array([sum(1 << i for i,t in enumerate(h) if t < 0) for h in H])
L = np.array(length, dtype=np.int16)
ids = np.arange(N, dtype=np.int32)
w0 = int(L.argmax())
assert (N, int(L[w0]), int((L == 36).sum())) == (51840,36,1)
rev = np.empty(N, dtype=np.int32)
rev[0] = w0
for u in range(1,N):
    rev[u] = S[rev[parent[u]], last[u]]
assert np.array_equal(rev[rev],ids) and np.all(L[rev] + L == 36)
full = np.array(support)[rev] == 63

def word(u):
    p = []
    while u:
        p.append(last[u])
        u = parent[u]
    return tuple(reversed(p))

def show(u):
    return ''.join(str(i+1) for i in word(u)) or 'e'

def read(s):
    u = 0
    for ch in s:
        u = S[u,int(ch)-1]
    return u

# Enumerate positive roots in the simple-root basis, recording words
# for their reflections by conjugation. Right and left reflections give
# exactly the same neighbor set at each vertex.
roots, reflword = [], {}
for i in range(6):
    r = tuple(int(i==j) for j in range(6))
    roots.append(r)
    reflword[r] = (i,)
for r in roots:
    for i in range(6):
        z = list(r)
        z[i] = sum(r[j] for j in adj[i])-r[i]
        z = tuple(z)
        if min(z) >= 0 and z not in reflword:
            roots.append(z)
            reflword[z] = (i,) + reflword[r] + (i,)
assert len(roots) == 36
R = np.empty((N,36), dtype=np.int32)
for j,r in enumerate(roots):
    col = ids
    for i in reflword[r]:
        col = S[col,i]
    R[:,j] = col
    assert np.array_equal(col[col],ids)
assert len(set(R[0])) == 36 and np.array_equal((L[R] < L[:,None]).sum(axis=1),L)

def ideal(u):
    take = np.zeros(N, dtype=bool)
    take[0] = True
    for i in word(u):
        take |= take[S[:,i]]
    return take

# A sentinel with value False pads the arrays of upper covers.
up = np.where(L[R] == L[:,None]+1, R, N)
levels = [(int(L.searchsorted(k)),int(L.searchsorted(k+1))) for k in range(37)]
groups = {'full <=10': full & (L[rev]<=10),
          'full >10': full & (L[rev]>10),
          'proper all': ~full}
stats, hist = Counter(), Counter()
failure = None
for v in np.flatnonzero((L>=2) & (L<=4)):
    w = rev[v]
    iw = ideal(w)
    q = iw[R].sum(axis=1, dtype=np.int16) - L[w]
    assert q[w] == 0 and np.all(q[iw] >= 0)
    positive = iw & (q>0)
    within = np.r_[positive,False]
    for lo,hi in reversed(levels):
        within[lo:hi] |= within[up[lo:hi]].any(axis=1)
    zero = iw & (q==0)
    signal = zero & within[:N]
    for name,group in groups.items():
        k = int(L[v])
        for col,mask in enumerate((iw,zero,signal)):
            stats[name,k,col] += int(np.count_nonzero(group & mask))
        xs = np.flatnonzero(signal & group)
        if not len(xs):
            continue
        ys = R[xs]
        J = (dr[xs] & dr[w])[:,None]
        ordinary = positive[ys] & (L[ys] > L[xs,None])
        eligible = ordinary & ((dr[ys] & J) == J)
        count = eligible.sum(axis=1)
        stats[name,k,3] += int(np.count_nonzero((ordinary & ~eligible).any(axis=1)))
        stats[name,k,4] += int(np.count_nonzero(count==1))
        stats[name,k,5] += int(np.count_nonzero(count==0))
        for t,n in zip(*np.unique(count,return_counts=True)):
            hist[name,int(t)] += int(n)
        if failure is None and np.any(count==0):
            x = xs[np.flatnonzero(count==0)[0]]
            z = np.flatnonzero(positive & ideal(rev[x])[rev])[0]
            failure = (v,rev[x],rev[z])

print("length(v) | comparable | zero at x | also positive in interval |",
      "some positive neighbor excluded | exactly one survives | none survives")
for name in groups:
    print(name)
    for k in (2,3,4):
        print(k, *(stats[name,k,col] for col in range(6)))
    print("survivor histogram:", sorted((t,n) for (g,t),n in hist.items() if g==name))

v,b,a = failure if failure is not None else tuple(map(read,("13","13254363243","13243")))
w,x,z = rev[[v,b,a]]
J = int(dr[x] & dr[w])
iw = ideal(w)
degree = iw[R].sum(axis=1)
assert iw[x] and iw[z] and ideal(z)[x]
print("COUNTEREXAMPLE" if failure is not None else "DIRECT CHECK OF NEAR MISS")
print("v,b,a,J =",show(v),show(b),show(a),tuple(i+1 for i in range(6) if J>>i&1))
print("length(w), degree(x), degree(z) =",int(L[w]),int(degree[x]),int(degree[z]))
ys = R[x]
eligible = ys[iw[ys] & (L[ys]>L[x]) & ((dr[ys]&J)==J)]
print("All eligible neighbors, as (c, degree(w0*c), defect):",
      sorted((show(rev[y]),int(degree[y]),int(degree[y]-L[w])) for y in eligible))
```
