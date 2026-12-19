```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from time import monotonic
import numpy as np
from sympy import Matrix, ZZ, eye
from sympy.matrices.normalforms import smith_normal_form

start = monotonic()
N, n = 11, 8
T = ((0,2),(2,4),(4,6),(6,8),(0,8),(8,10),(0,4),(0,6))
E = tuple(tuple(int(i == j) for i in range(n)) for j in range(n))
Z = (0,) * n

def arc(a,b):
    return (min(a,b), max(a,b))

def cross(u,v):
    a,b = u
    c,d = v
    return a<c<b<d or c<a<d<b

def mul(P,Q):
    R = Counter()
    for u,c in P.items():
        for v,d in Q.items():
            R[tuple(x+y for x,y in zip(u,v))] += c*d
    return R

@cache
def P(t):
    a,b = t
    if b-a in (1,N-1):
        return Counter({Z:1})
    if t in T:
        return Counter({E[T.index(t)]:1})
    k = next(i for i,s in enumerate(T) if cross(t,s))
    c,d = T[k]
    R = mul(P(arc(a,c)),P(arc(b,d))) + mul(P(arc(a,d)),P(arc(b,c)))
    return Counter({tuple(x-y for x,y in zip(u,E[k])):h for u,h in R.items()})

arcs = [t for t in combinations(range(N),2) if t[1]-t[0] not in (1,N-1)]
for a,b,c,d in combinations(range(N),4):
    assert mul(P((a,c)),P((b,d))) == mul(P((a,b)),P((c,d))) + mul(P((a,d)),P((b,c)))
print("All 330 Ptolemy identities verified. Support-size histogram:",
      sorted(Counter(len(P(t)) for t in arcs).items()), flush=True)

W = np.array(sorted((w for w in product((-1,0,1), repeat=n) if 0 in w),
                    key=lambda w:sum(x!=0 for x in w)), dtype=np.int64)
print("Weights:",len(W),"weight/direction pairs:",int((W==0).sum()),flush=True)

def normalize(v):
    return v if next(x for x in v if x) > 0 else tuple(-x for x in v)

ids, gens = {}, {}
for t in arcs:
    S = np.array(sorted(P(t)),dtype=np.int64)
    scores = W @ S.T
    masks, inv = np.unique(scores == scores.max(axis=1,keepdims=True),
                           axis=0,return_inverse=True)
    ids[t] = inv.reshape(-1)
    gens[t] = []
    for mask in masks:
        F = S[mask]
        gens[t].append(tuple(normalize(tuple(map(int,u-F[0]))) for u in F[1:]))

@cache
def classify(key):
    if not key:
        return (), ()
    A = Matrix(key).T
    D = smith_normal_form(A,domain=ZZ)
    inv = tuple(abs(int(D[i,i])) for i in range(min(D.shape)) if D[i,i])
    if all(s==1 for s in inv):
        return inv, ()
    # Adding e_j leaves rational rank unchanged precisely when the order is
    # finite. Then [L+Ze_j:L] is the ratio of the two determinantal divisors.
    from math import prod
    hits = []
    for j in range(n):
        D1 = smith_normal_form(A.row_join(eye(n)[:,j]),domain=ZZ)
        v = [abs(int(D1[i,i])) for i in range(min(D1.shape)) if D1[i,i]]
        if len(v)==len(inv):
            d = prod(inv)//prod(v)
            if d>1:
                hits.append((j,d))
    return inv,tuple(hits)

def run(label,U):
    U = tuple(U)
    assert len(set(U))==n and not any(cross(t,s) for t,s in combinations(U,2))
    F, ix = np.unique(np.stack([ids[t] for t in U],axis=1),
                      axis=0,return_index=True)
    torsion = Counter()
    tied = 0
    best = None
    for row,i in zip(F,ix):
        groups = [gens[t][r] for t,r in zip(U,row)]
        tied += sum(bool(g) for g in groups)>=2
        key = tuple(sorted(set(v for g in groups for v in g)))
        diag,hits = classify(key)
        if any(s>1 for s in diag):
            torsion[diag] += 1
        for j,d in hits:
            assert W[i,j]==0
            rec = (d, j, tuple(map(int,W[i])))
            if best is None or rec<best:
                best = rec
    print(label,"patterns",len(F),"with >=2 tied factors",tied,
          "nonsaturated",dict(torsion),"best (d,j0,w)",best,flush=True)
    if best is not None:
        d,j,w = best
        print("HIT initial",T,"factor triangulation",U,"direction",j+1,
              "weight",w,"d",d,flush=True)
        for t in U:
            h = max(sum(a*b for a,b in zip(w,u)) for u in P(t))
            print(t,[(u,c) for u,c in P(t).items()
                     if sum(a*b for a,b in zip(w,u))==h],flush=True)
        return True
    return False

for k in range(1,N):
    U = tuple(arc((a+k)%N,(b+k)%N) for a,b in T)
    if run("rotation +"+str(k),U):
        break
else:
    for k in (0,1,3):
        U = tuple(arc(k,(k+i)%N) for i in range(2,N-1))
        if run("factor fan "+str(k),U):
            break
print("Distinct generator matrices:",classify.cache_info().currsize,
      "seconds:",round(monotonic()-start,2))
```
