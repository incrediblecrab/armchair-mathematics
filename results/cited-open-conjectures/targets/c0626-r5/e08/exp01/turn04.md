```python
from itertools import product
from collections import Counter
import numpy as np

# The only orbit left by the heavy scale-8 screen has the five pairs
# (0,u), (e_j,u-e_j), j=2,...,5. Exhibit its unique normalized lift in
# each surviving marked case by checking the heavy packet box directly.
E = np.eye(5, dtype=np.int16)
u = E[0]
H = np.array([0*u, *E, *(u-v for v in E[1:])])
axes = (1,2,3,4,5)
marks = [(0,1,2), (0,2,3)]
def support(q, caps):
    F = np.zeros((5*q+1,)+(q,)*5, dtype=bool)
    F[(0,)*6] = True
    for v,c in zip(H,caps):
        A = F.copy()
        for n in range(1,c+1):
            A[n:] |= np.roll(F[:-n], tuple(n*v), axis=axes)
        F = A
    assert not F[(q,0,0,0,0,0)] and not F[(5*q,0,0,0,0,0)]
    return F

def avoids(F,q,x):
    return ~(F[(q,)+tuple(x.T)] | F[(5*q,)+tuple(x.T)])
def test(F,q,a,b,X,Y):
    # Evaluate each row (X[i],Y[i]); n,m are numbers of light packets.
    good = np.arange(len(X))
    for n,m in product(range(a+1),range(b+1)):
        if not (n or m): continue
        if not len(good): break
        ix = tuple(((-n*X[good]-m*Y[good]) & (q-1)).T)
        good = good[~(F[(q-n-m,)+ix] | F[(5*q-n-m,)+ix])]
    return good

def single(F,q,a,X):
    good = np.arange(len(X))
    for n in range(1,a+1):
        ix = tuple(((-n*X[good]) & (q-1)).T)
        good = good[~(F[(q-n,)+ix] | F[(5*q-n,)+ix])]
    return good

stats = Counter()
for m in marks:
    c4 = [2 if j in m else 3 for j in range(10)]
    F = support(4,c4)
    V = np.array(list(product(range(4),repeat=5)),dtype=np.int16)
    I = single(F,4,1,V)
    J,K = np.repeat(I,len(I)), np.tile(I,len(I))
    idx = test(F,4,1,1,V[J],V[K])
    pairs = list(zip(J[idx].tolist(),K[idx].tolist()))
    print("medium indices",m,"unique heavy mod8 lift",H.tolist(),
          "mod4 single labels",len(I),"joint ordered",len(pairs),
          "joint diagonal",sum(i==j for i,j in pairs),flush=True)
    offsets = 4*np.array(list(product(range(2),repeat=5)),dtype=np.int16)
    X = np.vstack([np.repeat(V[i,None,:]+offsets,32,axis=0) for i,j in pairs])
    Y = np.vstack([np.tile(V[j,None,:]+offsets,(32,1)) for i,j in pairs])
    c8 = [5 if j in m else 7 for j in range(10)]
    survivors = []
    for lost in [-1,*range(12)]:
        C = c8.copy()
        if 0 <= lost < 10: C[lost] -= 1
        if lost in (10,11): F = Fbase
        else: F = support(8,C)
        if lost == -1: Fbase = F
        a,b = 3-int(lost==10),3-int(lost==11)
        idx = test(F,8,a,b,X,Y)
        typ = ('none' if lost==-1 else 'light' if lost>=10 else
               'medium' if lost in m else 'high')
        stats[typ+'_boxes'] += 1
        stats[typ+'_ordered_pairs'] += len(idx)
        print("  lost",lost,"ordered mod8 survivors",len(idx),
              "examples",[(X[k].tolist(),Y[k].tolist()) for k in idx[:3]],flush=True)
        for k in idx:
            survivors.append((lost,tuple(X[k].tolist()),tuple(Y[k].tolist())))
    print("distinct mod8 ordered light pairs over all loss positions",
          len({(x,y) for _,x,y in survivors}),flush=True)
print("totals",dict(stats))
```
