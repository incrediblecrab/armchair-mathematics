```python
import numpy as np
from collections import Counter

# Figure 2: chain 1-2-3-4-5-6-7, with 8 attached to 3.
C = 2*np.eye(8, dtype=np.int16)
for i,j in [(i,i+1) for i in range(6)] + [(2,7)]:
    C[i,j] = C[j,i] = -1
E = np.eye(8, dtype=np.int16)
todo = [tuple(a) for a in E]
seen = set(todo)
for a in todo:
    for i,c in enumerate(C @ a):
        h = list(a)
        h[i] -= c
        h = tuple(h)
        if h not in seen:
            seen.add(h)
            todo.append(h)
pos = sorted((a for a in seen if min(a) >= 0), key=lambda a:(sum(a),a))
H = len(pos)
assert H == 120 and len(seen) == 240
roots = np.array(pos + [tuple(-x for x in a) for a in pos], dtype=np.int16)
ri = {tuple(a):i for i,a in enumerate(roots)}
simple = np.array([ri[tuple(a)] for a in E])
T = np.array([[ri[tuple(h)] for h in roots - ((roots @ C @ a)[:,None])*a]
              for a in roots[:H]], dtype=np.uint8)
S = T[simple]
identity = np.arange(2*H, dtype=np.uint8)
theta = roots[H-1]
a0,b0 = H-1,ri[tuple(theta-E[6])]
J = [0,1,2,3,4,7]
assert [i for i in range(8) if (S[i,a0],S[i,b0]) == (a0,b0)] == J
assert tuple(C @ theta) == (0,0,0,0,0,0,1,0)
Jmask = sum(1<<i for i in J)

# A BFS word gives the minimal representative z; its opposite w0*z is maximal.
pairs = [(a0,b0)]
index = {pairs[0]:0}
parent,letter,length = [-1],[-1],[0]
for p,(a,b) in enumerate(pairs):
    for i in range(8):
        h = int(S[i,a]),int(S[i,b])
        if h not in index:
            index[h] = len(pairs)
            pairs.append(h)
            parent.append(p)
            letter.append(i)
            length.append(length[p]+1)
N = len(pairs)
assert N == 13440
L = np.array(length, dtype=np.int16)
F = np.empty((N,2*H), dtype=np.uint8)
F[0] = identity
for z in range(1,N):
    F[z] = S[letter[z], F[parent[z]]]
assert np.array_equal((F[:,:H]>=H).sum(axis=1), L)
assert not (F[:,simple[J]] >= H).any()

a,b = np.array(pairs).T
lookup = np.full((2*H,2*H), -1, dtype=np.int16)
lookup[a,b] = np.arange(N)
R = np.ascontiguousarray(lookup[T[:,a],T[:,b]].T)  # coset of r*z
step = R[:,simple].T.astype(np.intp)
assert R.min() == 0
down = np.empty((N,H), dtype=bool)
down[np.arange(N)[:,None], F[:,:H] % H] = F[:,:H] >= H
assert np.array_equal(down.sum(axis=1), L)

# Actual descents of r*z, NOT those of its projected representative.
dm = np.zeros((N,H), dtype=np.uint8)
for i in range(8):
    dm |= (T[:, F[:,simple[i]]].T >= H).astype(np.uint8) << i
literal = (dm & Jmask) == 0
desc = (F[:,simple]>=H) @ (1 << np.arange(8))
tops = np.flatnonzero((3<=L) & (L<=8) & (desc == (1<<5 | 1<<6)))

# All minimal p <= z, exactly by subwords: omit or use the first letter.
# Taking the coset commutes with left multiplication. Little-endian bit p
# is set iff the coset occurs among the subwords of a reduced word for z.
low = np.zeros((N,(N+7)//8),dtype=np.uint8)
low[0,0] = 1
for z in range(1,N):
    row = np.unpackbits(low[parent[z]],count=N,bitorder="little")
    low[z] = np.packbits(row | row[step[letter[z]]],bitorder="little")
lowbits = [int.from_bytes(row.tobytes(),"little") for row in low]

def data(v):
    inside = (low[:,v//8] & (1<<(v%8))) != 0
    blocked = (~inside[R]).sum(axis=1)
    assert inside[v] and blocked[v] == L[v] and np.all(blocked[inside] <= L[v])
    positive = inside & (blocked < L[v])
    bits = int.from_bytes(np.packbits(positive,bitorder="little").tobytes(),"little")
    anywhere = np.fromiter((bool(row & bits) for row in lowbits), bool, N)
    raw = down & positive[R]
    kept = raw & literal
    return inside,blocked,positive,anywhere,raw,kept

stats = np.zeros((9,10),dtype=np.int64)
hist = Counter()
best = None
for vv in tops:
    v = int(vv)
    k = int(L[v])
    inside,blocked,positive,anywhere,raw,kept = data(v)
    zero = inside & (blocked == k)
    nr,nk = raw.sum(axis=1),kept.sum(axis=1)
    need = zero & anywhere
    fail = need & (nk==0)
    assert not np.any(zero & (nr>0) & ~anywhere)
    stats[k] += [1,inside.sum(),zero.sum(),need.sum(),
                 (zero & (nr>0)).sum(),(zero & (nk>0)).sum(),
                 nr[zero].sum(),nk[zero].sum(),(zero & (nr>nk)).sum(),fail.sum()]
    hist.update(map(int,nk[need]))
    for priority,mask in enumerate([fail,need & (nr>nk) & (nk==1),
                                     need & (nr>nk),need]):
        ids = np.flatnonzero(mask)
        if ids.size:
            z = int(ids[0])
            score = (priority,int(L[z])-k,k,v,z)
            if best is None or score < best:
                best = score
            break

print("theta",tuple(map(int,theta)),"orbit",N,"max minimal length",int(L.max()))
print("k : tops, intervals, zero, zero+positive_anywhere, zero+raw_hit, "
      "zero+literal_hit, raw_positive_edges_at_zero, literal_positive_edges_at_zero, "
      "zeros_with_discarded_positive_edge, failures")
for k in range(3,9):
    print(k,stats[k].tolist())
print("total",stats.sum(axis=0).tolist())
print("number of positive literal neighbors : number of intervals needing detection",
      sorted(hist.items()))

if best is not None:
    priority,_,k,v,z = best
    inside,blocked,positive,anywhere,raw,kept = data(v)
    def word(u):
        out = []
        while u:
            out.append(letter[u]+1)
            u = parent[u]
        return tuple(out)
    def red(g):
        reverse = []
        while True:
            ds = np.flatnonzero(g[simple]>=H)
            if not ds.size:
                assert np.array_equal(g,identity)
                return reverse[::-1]
            i = int(ds[0])
            reverse.append(i)
            g = g[S[i]]
    def above_v(g):
        h = F[v]
        for i in reversed(red(g)):
            if h[simple[i]] >= H:
                h = h[S[i]]
        return np.array_equal(h,identity)
    def deletions(g):
        p = identity
        for i in red(g):
            r = int(p[simple[i]])
            assert r < H
            yield r,T[r,g]
            p = p[S[i]]
    def root(r):
        return tuple(map(int,roots[r]))
    def audit(g):
        assert above_v(g)
        missing = [r for r,h in deletions(g) if not above_v(h)]
        coset = int(lookup[g[a0],g[b0]])
        assert len(missing) == blocked[coset]
        return H-len(missing),[root(r) for r in missing]
    def actual_DR_opposite(g):
        return tuple(i+1 for i in range(8) if g[simple[i]] < H)

    print("sample", "FAILURE" if priority==0 else "detected",
          "w=w0*v, x=w0*z; v word",word(v),"z word",word(z))
    print("lengths w,x",H-k,H-int(L[z]),"D_R(w),D_R(x)",
          actual_DR_opposite(F[v]),actual_DR_opposite(F[z]))
    print("x degree, excluded left roots (independent deletion audit)",audit(F[z]))
    literals = []
    for r,h in deletions(F[z]):
        if not above_v(h):
            continue
        dr = actual_DR_opposite(h)
        assert set(dr) == {i+1 for i in range(8) if not (int(dm[z,r]) & (1<<i))}
        if all(j+1 in dr for j in J):
            literals.append(r)
            print("literal neighbor: left root, length, degree, actual right descents",
                  root(r), H-int((h[:H]>=H).sum()), audit(h)[0], dr)
    assert set(literals)==set(np.flatnonzero(down[z] & inside[R[z]] & literal[z]))
    lost = np.flatnonzero(raw[z] & ~literal[z])
    if lost.size:
        r = int(lost[0])
        h = T[r,F[z]]
        print("discarded positive y=s_r*x: left root, length, actual right descents, "
              "(degree, excluded left roots)",root(r),H-int((h[:H]>=H).sum()),
              actual_DR_opposite(h),audit(h))
    p = next(p for p in np.flatnonzero(positive) if (lowbits[z] >> int(p)) & 1)
    print("positive maximal witness w0*p: p word, (degree, excluded left roots)",
          word(int(p)),audit(F[p]))
```
