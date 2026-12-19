```python
import itertools
import numpy as np
from scipy.sparse import csr_matrix

R = 10
base = (3, 2, 1)
ori = sorted(set(itertools.permutations(base)))
ori = sorted(tuple(s[i]*p[i] for i in range(3)) for p in ori
             for s in itertools.product((-1, 1), repeat=3))
oi = {v: i for i, v in enumerate(ori)}
O = np.array(ori, dtype=np.int16)
P = np.array([p for p in itertools.product(range(-R, R+1), repeat=3)
              if sum(p) % 2 == 0], dtype=np.int16)
M, F = len(P), len(O)
N = M*F
pi = {tuple(p): i for i, p in enumerate(P)}
grid = np.full((2*R+1,)*3, -1, np.int32)
grid[tuple((P+R).T)] = np.arange(M)
roots = np.array([(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,-1,0),
                  (1,0,1), (1,0,-1), (0,1,1), (0,1,-1)], dtype=np.int16)

# An element acts by u -> p + g(u), with orientation encoded by g(base).
# base/8 is interior to the fundamental alcove.
ln = np.zeros((M,F), np.int16)
lines, opposite = [], []
for a in roots:
    av = a if a@a == 2 else 2*a
    ln += np.abs((P@a)[:,None] - ((O@a)<0)[None,:].astype(np.int16))
    _, line = np.unique(np.cross(P, av), axis=0, return_inverse=True)
    lines.append(line.ravel())
    opposite.append(np.array([oi[tuple(r-(r@a)*av)] for r in O]))
ln = ln.ravel()
order = np.argsort(ln, kind="stable").astype(np.int32)
rankid = np.empty(N+1, np.int32)
rankid[order] = np.arange(N)
rankid[N] = N
ids = rankid[:N].reshape(M,F)
L = np.r_[ln[order], np.int16(1000)]
hist = np.bincount(L[:N])
starts = np.r_[0, hist.cumsum()]
assert hist[0] == hist[-1] == 1 and len(hist)-1 == 99

# Right multiplication by the walls x1+x2=1, x1=x2, x2=x3, x3=0.
linear = np.array([(-2,-3,1), (2,3,1), (3,1,2), (3,2,-1)])
right = np.full((N+1,4), N, np.int32)
for g, r in enumerate(O):
    axes, signs = 3-np.abs(r), np.sign(r)
    for s in range(4):
        h = oi[tuple(signs*linear[s,axes])]
        Q = P + (signs*np.array([1,1,0])[axes] if s == 0 else 0)
        valid = np.all(np.abs(Q)<=R, axis=1)
        j = grid[tuple((Q[valid]+R).T)]
        assert np.all(j >= 0)
        right[ids[valid,g],s] = ids[j,h]
assert ids[pi[(0,0,0)],oi[base]] == 0

def ptr(counts):
    return np.r_[np.int32(0), np.cumsum(counts, dtype=np.int32)]

# For v = u*s reduced, its deletion list is [d*s : d in del(u)] + [u].
# Keep every deletion as a reflection edge, not only rank-one drops.
dp = ptr(L[:N])
di = np.empty(dp[-1], np.int32)
cc = np.zeros(N, np.int32)
cover_parts = []
last = np.empty((1,0), np.int32)
last_s = np.full(N, -1, np.int8)
for k in range(1,len(hist)):
    lo, hi = starts[k:k+2]
    choices = right[lo:hi]
    desc = L[choices] == k-1
    assert desc.any(axis=1).all()
    s = desc.argmax(axis=1)
    par = choices[np.arange(hi-lo),s]
    last_s[lo:hi] = s
    block = di[dp[lo]:dp[hi]].reshape(hi-lo,k)
    if k > 1:
        block[:,:-1] = right[last[par-starts[k-1]], s[:,None]]
    block[:,-1] = par
    ranks = L[block]
    assert (ranks < k).all() and ((k-ranks)%2 == 1).all()
    covers = ranks == k-1
    cc[lo:hi] = covers.sum(axis=1)
    cover_parts.append(block[covers])
    last = block
cp = ptr(cc)
ci = np.concatenate(cover_parts)
del cover_parts
def adjacency(indices, offsets):
    return csr_matrix((np.ones(len(indices), bool), indices, offsets), shape=(N,N))
down = adjacency(di,dp)
up = down.T.tocsr()
cu = adjacency(ci,cp).T.tocsr()
assert np.all(np.diff(cu.indptr)[:-1] > 0)

def word(v):
    out = []
    while v:
        s = int(last_s[v])
        out.append(s)
        v = right[v,s]
    return tuple(reversed(out))

def certificate(w,x,y,z):
    # Independent subword membership and direct affine-mirror degrees.
    sub = np.zeros(N+1,bool)
    sub[0] = True
    for s in word(w):
        nxt = right[np.flatnonzero(sub),s]
        assert N not in nxt
        sub[nxt] = True
    def neighbors(v):
        j,g = divmod(int(order[v]), F)
        dest = np.concatenate([ids[line==line[j], h[g]]
                               for line,h in zip(lines,opposite)])
        dest = dest[sub[dest]]
        assert len(np.unique(dest)) == len(dest)
        return dest
    def record(v):
        return ("".join(map(str,word(v))) or "e", int(L[v]), len(neighbors(v)))
    nx = neighbors(x)
    higher = nx[L[nx]>L[x]]
    assert len(nx) == L[w] and y in higher and L[y] == L[x]+1
    assert all(len(neighbors(v)) == L[w] for v in higher)
    assert z in neighbors(y) and L[z]>L[y] and len(neighbors(z))>L[w]
    print("CERTIFICATE (word,length,degree); interval size", int(sub.sum()))
    for name,v in zip("wxyz",(w,x,y,z)):
        print(name, record(v))
    print("all upward neighbors of x:", sorted(map(record,higher), key=lambda r:(r[1],r[0])))

dominance_coords = np.cumsum(np.sort(np.abs(P),axis=1)[:,::-1],axis=1)
minus = oi[(-3,-2,-1)]
seen = set()
total = np.zeros(9,np.int64)
print("columns: parents, parent_cosets, distinct_cuts, cut_vertices, zeros,"
      " cuts_with_D, D_vertices, D_without_positive_cover, U_to_D_hits", flush=True)

def run():
    for a in range(R+1):
        row = np.zeros_like(total)
        for b in range(a+1):
            for c in range(b+1):
                if (a+b+c)%2:
                    continue
                H = ids[pi[(-a,-b,-c)],minus]
                assert L[H] == 9+5*a+3*b+c
                ws = ci[cp[H]:cp[H+1]]
                assert len(ws)==len(set(ws)) and 0<len(ws)<64
                dtype = np.uint16 if len(ws)<=16 else np.uint64
                mask = np.zeros(N,dtype=dtype)
                bits = [dtype(1<<j) for j in range(len(ws))]
                mask[ws] = bits
                # Simultaneously form all I_w by downward closure along covers.
                for k in range(int(L[H])-2,-1,-1):
                    lo,hi = starts[k:k+2]
                    p = cu.indptr[lo:hi+1]
                    mask[lo:hi] = np.bitwise_or.reduceat(
                        mask[cu.indices[p[0]:p[-1]]],p[:-1]-p[0])
                inH = mask != 0
                inH[H] = True
                pts = np.all(dominance_coords <= (a,a+b,a+b+c),axis=1)
                assert np.all(inH[ids] == pts[:,None])
                row[:2] += (1, int(pts.sum()))

                # In I_H all orientations are present over each included p.
                # For each of the nine directions every point on the coroot
                # line supplies exactly one neighbor of the opposite orientation.
                dHpt = sum(np.bincount(line[pts], minlength=line.max()+1)[line]
                           for line in lines)
                dH = dHpt[order//F]
                assert dH[H] == L[H]
                for w,bit in zip(ws,bits):
                    if int(w) in seen:
                        continue
                    seen.add(int(w))
                    active = (mask & bit) != 0
                    lost = np.flatnonzero(inH & ~active)
                    # A lost neighbor of a retained vertex must lie above it.
                    boundary = np.bincount(down[lost].indices, minlength=N)
                    degree = dH-boundary
                    assert degree[w] == L[w] and np.all(degree[active]>=L[w])
                    zs = np.flatnonzero(active & (degree==L[w]))
                    pos = active & (degree>L[w])
                    detected = up[zs] @ pos
                    ds,us = zs[detected],zs[~detected]
                    row[2:8] += (1, int(active.sum()), len(zs), int(bool(len(ds))),
                                 len(ds), len(ds)-np.count_nonzero(cu[ds] @ pos))
                    if len(ds):
                        D = np.zeros(N,bool)
                        D[ds] = True
                        hits = us[cu[us] @ D]
                        if len(hits):
                            row[8] += len(hits)
                            x = hits[0]
                            cover = cu.indices[cu.indptr[x]:cu.indptr[x+1]]
                            y = cover[D[cover]][0]
                            adj = up.indices[up.indptr[y]:up.indptr[y+1]]
                            z = adj[pos[adj]][0]
                            print("H parameter", (a,b,c), flush=True)
                            certificate(w,x,y,z)
                            return
        total[:] += row
        print("a =",a, row.tolist(),flush=True)
    assert tuple(total[:2]) == (146,270990)
    print("TOTAL", total.tolist(), flush=True)

run()
```
