```python
from itertools import product
from math import comb, prod
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

# Cells: 5..14, 1..2, 3..4, 15, 16, 17, 18..30.
d = np.array([10, 2, 2, 1, 1, 1, 13])
M = 170532508
V, W, masks = [], [], []
common = 0
for v in product(*(range(int(h)+1) for h in d)):
    a,b,c,e,f,g,h = v
    rank = sum(v)
    inside = (a+b+c, a+c+e+f, a+b+e+g)
    m = sum(1 << i for i,t in enumerate(inside) if t >= 8 and rank-t <= 7)
    w = prod(comb(int(s),t) for s,t in zip(d,v))
    if m == 7:
        common += w
    elif m:
        V.append(v); W.append(w); masks.append(m)
V = np.array(V, dtype=np.int16)
W = np.array(W, dtype=np.int64)
masks = np.array(masks)
K = V.sum(axis=1)
N = len(V)
assert all(common + W[(masks & i) != 0].sum() == M for i in (1,2,4))
I, J = [], []
for i in range(N):
    js = np.flatnonzero(((masks & masks[i]) == 0) & (np.arange(N) > i))
    z = np.maximum(0, V[js] + V[i] - d).sum(axis=1)
    js = js[z <= np.maximum(1, K[i]+K[js]-29)]
    I.extend([i]*len(js)); J.extend(js.tolist())
I, J = np.array(I, dtype=int), np.array(J, dtype=int)
nbr = [set() for _ in range(N)]
for i,j in zip(I.tolist(),J.tolist()):
    nbr[i].add(j); nbr[j].add(i)
classes = [set(np.flatnonzero(masks == t).tolist()) for t in (1,2,4)]
nc = [s & classes[2] for s in nbr]
tri = []
for i in sorted(classes[0]):
    for j in sorted(nbr[i] & classes[1]):
        tri.extend((i,j,k) for k in sorted(nc[i] & nc[j]))
T = np.array(tri, dtype=np.int32).reshape(-1,3)
del tri
print("proper profiles by mask:", sorted(Counter(masks.tolist()).items()))
print("triple-common weight, proper weight, edges, profile triangles:",
      common, int(W.sum()), len(I), len(T), flush=True)

# Exact triangle lift. In a d-cell with three counts summing to s, the
# minimum sum of the three pair intersections is max(0,s-d,2*s-3*d).
# For d <= s <= 2*d, start at each pair's individual minimum and assign
# the deficit to any pairs: use those pair-only patterns and fill with
# singleton patterns. Outside this interval use disjoint ones or zeros.
# Thus unused edge capacities are interchangeable when allocating deficits.
ok = np.empty(len(T), dtype=bool)
example = {}
for off in range(0,len(T),10000):
    sl = slice(off,off+10000)
    i,j,k = T[sl].T
    s = V[i]+V[j]+V[k]
    need = np.maximum(np.maximum(0,s-d),2*s-3*d).sum(axis=1)
    cap = sum(np.maximum(1,K[a]+K[b]-29) for a,b in ((i,j),(j,k),(k,i)))
    ok[sl] = need <= cap
    for yes in (True,False):
        ix = np.flatnonzero(ok[sl] == yes)
        if yes not in example and len(ix):
            u = ix[0]
            example[yes] = (V[T[off+u]].tolist(),int(need[u]),int(cap[u]))
print("simultaneously realizable triangles:", int(ok.sum()), "examples (profiles,need,cap):", example, flush=True)

# Find a sparse whole-profile certificate by separating triangles. Check
# each resulting dual bound in integer arithmetic, independently of HiGHS.
E = len(I)
Aedge = coo_matrix((np.ones(2*E),(np.repeat(np.arange(E),2),
                        np.column_stack((I,J)).ravel())),shape=(E,N)).tocsr()
from scipy.sparse import vstack
for label, U in (("whole",T), ("lifted triangles",T[ok])):
    active = []
    for it in range(25):
        if active:
            C = U[active]
            Atri = coo_matrix((np.ones(C.size),(np.repeat(np.arange(len(C)),3),
                               C.ravel())),shape=(len(C),N)).tocsr()
            A = vstack((Aedge,Atri),format='csr')
        else:
            A = Aedge
        res = linprog(-W, A_ub=A, b_ub=np.ones(A.shape[0]),bounds=(0,1),method="highs")
        assert res.success, res.message
        viol = res.x[U].sum(axis=1)-1
        ix = np.flatnonzero(viol > 1e-7)
        if len(ix):
            if len(ix)>4000:
                ix = ix[np.argpartition(viol[ix],-4000)[-4000:]]
            active.extend(ix.tolist())
            continue
        den = 1000000
        y = np.maximum(0,np.rint(-res.ineqlin.marginals*den)).astype(np.int64)
        cover = np.bincount([],minlength=N).astype(np.int64)
        np.add.at(cover,I,y[:E]); np.add.at(cover,J,y[:E])
        if active:
            for col in U[active].T:
                np.add.at(cover,col,y[E:])
        ub = common + Fraction(int(y.sum()+np.maximum(0,W*den-cover).sum()),den)
        x = np.rint(res.x*den).astype(np.int64)
        feasible = (np.all((0<=x)&(x<=den)) and np.all(x[I]+x[J]<=den)
                    and np.all(x[U].sum(axis=1)<=den))
        lb = common+Fraction(int(W@x),den) if feasible else None
        print(label, "exact LP bracket:", lb, ub, "positive dual edges/triangles:",
              int((y[:E]>0).sum()),int((y[E:]>0).sum()),flush=True)
        if label == "whole" and active:
            print("positive whole-triangle multipliers with/without a lift:",
                  Counter(ok[np.array(active)[y[E:]>0]].tolist()),flush=True)
        break
    else:
        print(label, "triangle separation unfinished", flush=True)
```
