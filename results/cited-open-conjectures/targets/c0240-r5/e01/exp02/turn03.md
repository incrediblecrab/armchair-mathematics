```python
from itertools import combinations, permutations
from functools import reduce
from operator import and_
from math import gcd
from time import monotonic
import numpy as np

def rot(x, s, n):
    s %= n
    return ((x << s) | (x >> (n-s))) & ((1 << n)-1)

def exact(H):
    K = [-1]*128
    out = 0
    for a in range(1,128):
        b = a & -a
        K[a] = K[a ^ b] & H[b.bit_length()-1]
        w = 1 << K[a].bit_count()
        out += w if a.bit_count() % 2 else -w
    return out

pairs = list(combinations(range(4),2))
# Opposite edges of a tetrahedron form the three perfect matchings.
matching = (0,1,2,2,1,0)
assign = list(permutations(range(3)))
lut = np.array([i.bit_count() for i in range(65536)], dtype=np.int64)
def wt(x):
    return 1 << (lut[x & 65535] + lut[(x >> 16) & 65535])

def search(n):
    full = (1 << n)-1
    units = [u for u in range(1,n) if gcd(n,u)==1]
    Q = np.array(list(combinations(range(n),4)),dtype=np.int16)
    seen = set()
    tested = near = anchors = layouts = unresolved = 0
    for runs in (2,3):
        for cuts in combinations(range(1,n),2*runs-1):
            starts, ends = (0,)+cuts[1::2], cuts[::2]
            D = sum((1 << e)-(1 << s) for s,e in zip(starts,ends))
            d = D.bit_count()
            if d < 4 or n-d < 4 or D in seen:
                continue
            if any(rot(D,-s,n) < D for s in starts[1:]):
                continue
            X = [rot(D,s,n) for s in range(n)]
            if X.count(D) != 1:
                continue
            tested += 1
            near2 = [(s,D & X[s]) for s in range(1,n) if (D & X[s]).bit_count() >= d-2]
            G = [(s,t) for (s,h),(t,k) in combinations(near2,2)
                 if (h & k).bit_count() >= d-2]
            if not G:
                continue
            near += 1
            pts = [s for s in range(n) if D >> s & 1]
            for u in units:
                v = sum(1 << ((u*s)%n) for s in pts)
                for s in range(n):
                    if v >> s & 1 and not (v >> ((s-1)%n) & 1):
                        seen.add(rot(v,-s,n))
            Xn = np.array(X,dtype=np.int64)
            cap = 1 << d
            for u,v in G:
                if (u,v) != min((u,v),tuple(sorted((n-u,v-u))),
                                 tuple(sorted((n-v,n+u-v)))):
                    continue
                anchors += 1
                A = (0,u,v)
                h = D & X[u] & X[v]
                e = d-h.bit_count()
                assert e in (1,2)
                # Take a maximum-size line as anchor. Another line lies in
                # a common d-set with h, so at most (1-2^-e) of its cube is new.
                # A win needs >=3 other loss-2 lines if e=2, or >=1
                # other line of loss <=2 if e=1.
                E = np.zeros((n,n),dtype=np.bool_)
                for a in A:
                    for s,t in G:
                        j,k = (a+s)%n,(a+t)%n
                        if j not in A and k not in A:
                            E[j,k] = E[k,j] = True
                want = 3 if e == 2 else 1
                if E.sum() < 2*want:
                    continue
                keep = sum(E[Q[:,i],Q[:,j]].astype(np.int8) for i,j in pairs) >= want
                for a in A:
                    keep &= np.all(Q != a,axis=1)
                q = Q[keep]
                if not len(q):
                    continue
                slabs = [[X[a] & Xn[q[:,i]] & Xn[q[:,j]] for i,j in pairs] for a in A]
                W = [[wt(k) for k in row] for row in slabs]
                new = [[w-wt(k & h) for w,k in zip(ww,kk)] for ww,kk in zip(W,slabs)]
                wh = 1 << h.bit_count()
                for perm in assign:
                    g = [perm[k] for k in matching]
                    eligible = (sum((W[a][b] >= cap//4).astype(np.int8)
                                    for b,a in enumerate(g)) >= want)
                    if e == 2:
                        eligible &= np.maximum.reduce([W[a][b] for b,a in enumerate(g)]) <= wh
                    layouts += int(eligible.sum())
                    eligible &= wh + sum(new[a][b] for b,a in enumerate(g)) > cap
                    for idx in np.flatnonzero(eligible):
                        unresolved += 1
                        H = [h]+[int(slabs[a][b][idx]) for b,a in enumerate(g)]
                        N = exact(H)
                        if N > cap:
                            shifts = A+tuple(map(int,q[idx]))
                            B = full ^ D
                            assert all(any(rot(B,s,n) & (k|l) == 0 for s in shifts)
                                       for k in H for l in H)
                            elems = lambda x: tuple(i for i in range(n) if x >> i & 1)
                            print("COUNTEREXAMPLE",dict(n=n,D=pts,shifts=shifts,
                                  H=list(map(elems,H)),N=N,cap=cap),flush=True)
                            return True
    print("n",n,"aperiodic_targets_examined",tested,"affine_near_targets",near,
          "near_anchor_orbits",anchors,"layouts_after_edge_filter",layouts,
          "requiring_full_IE",unresolved,"wins",0,flush=True)
    return False

start = monotonic()
for n in (18,19,20,21,22,23,24,25,26,27,28,29,30,31,32):
    if search(n) or monotonic()-start > 185:
        break
```
