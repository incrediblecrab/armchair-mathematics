```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Every rank-seven 11-site double set extends a rank-seven 10-site set.
# Classify the latter by its two-dimensional space of affine relations:
# an unordered multiset of ten columns of F_3^2 of sum zero, up to GL(2,3).
def make_table(h):
    p = 3**np.arange(h)
    X = (np.arange(3**h)[:,None]//p%3).astype(np.int16)
    add = np.empty((len(X),len(X)),dtype=np.int16)
    for i in range(0,len(X),36):
        add[i:i+36] = ((X[i:i+36,None,:]+X[None,:,:])%3)@p
    return X,p,add,((-X%3)@p).astype(np.int16)
X,p,add,neg = make_table(7)
F = np.array([(i%3,i//3) for i in range(9)],dtype=np.int16)
GL = np.array([((F@np.array([[a,b],[c,d]])%3)@[1,3])
               for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3])
def pm(t):
    if not t:
        yield ()
    else:
        for i in range(1,len(t)):
            for m in pm(t[1:i]+t[i+1:]):
                yield ((t[0],t[i]),)+m
pairs = list(combinations(range(10),2))
P = np.array(pairs)
MM = np.array([list(pm(tuple(i for i in range(10) if i not in s))) for s in pairs])
assert MM.shape==(45,105,4,2)

def templates():
    seen = set()
    for B in combinations(range(18),8):
        row = tuple(b-a-1 for a,b in zip((-1,)+B,B+(18,)))
        if row in seen or np.any((row@F)%3):
            continue
        row = np.array(row)
        seen.update(tuple(a) for a in row[GL])
        vals = np.repeat(F,row,axis=0)
        weights = np.count_nonzero(vals@F[1:].T%3,axis=0)
        if weights.min()<4: # no rank deficiency, coincident sites or cap triples
            continue
        u,v = next((u,v) for u,v in pairs
                   if (vals[u,0]*vals[v,1]-vals[u,1]*vals[v,0])%3)
        J = [i for i in range(10) if i not in (u,v)]
        V = vals[[u,v]].T
        a,b,c,d = V.ravel()
        inv = (a*d-b*c)*np.array([[d,-b],[-c,a]])%3
        D = np.zeros((10,7),dtype=np.int16)
        D[J[1:]] = np.eye(7,dtype=np.int16)
        D[[u,v]] = (-inv@vals[J].T@D[J])%3
        assert not np.any(vals.T@D%3)
        yield (D@p).astype(np.int16)

def process(D):
    # For each of 45 omitted old pairs and 105 matchings of its complement
    # compute its four-edge span explicitly; discard dependent matchings.
    E = add[D[MM[:,:,:,1]],neg[D[MM[:,:,:,0]]]]
    H = np.zeros((45,105,1),dtype=np.int16)
    ok = np.ones((45,105),dtype=bool)
    for i in range(4):
        e = E[:,:,i,None]
        ok &= ~(H==e).any(axis=2)
        H = np.concatenate((H,add[H,e],add[H,neg[e]]),axis=2)
    fifth = add[D[P[:,1]],neg[D[P[:,0]]]][:,None,None]
    full = ok & ~(H==fifth).any(axis=2)
    cov = np.zeros(len(X),dtype=bool)
    for arr in (H,add[H,fifth],add[H,neg[fifth]]):
        cov[arr[full].ravel()]=True
    holes = np.flatnonzero(~cov)
    assert len(holes)%2==0 and cov[0]
    # p_j(t) counts independent four-matchings on the old sites avoiding
    # j for which t lies in their span H. Their other omitted site is spare.
    C = np.zeros((10,len(X)),dtype=np.int16)
    for i,(u,v) in enumerate(pairs):
        c = np.bincount(H[i,ok[i]].ravel(),minlength=len(X)).astype(np.int16)
        C[u] += c
        C[v] += c
    mask = np.ones(len(X),dtype=bool)
    mask[D]=False
    mask[neg[add[D[P[:,0]],D[P[:,1]]]]]=False
    ext = np.flatnonzero(mask)
    unresolved = np.zeros(len(X),dtype=np.int16)
    for x in holes:
        if x>neg[x]:
            continue
        zs = ext
        for j in range(10):
            # For y=z-d_j, a fifth pair succeeds at x precisely when y is
            # nonzero modulo H and x is 0, y or -y modulo H. All-failure
            # requires the sets of H containing x, x+y, x-y to be identical,
            # hence their counts equal, and at most the count containing y.
            y = add[zs,neg[D[j]]]
            a = C[j,x]
            keep = ((C[j,add[x,y]]==a) & (C[j,add[x,neg[y]]]==a) & (C[j,y]>=a))
            zs = zs[keep]
            if not len(zs):
                break
        unresolved[zs] += 2
    return len(holes),Counter(map(int,unresolved[ext])),int(unresolved.max()),int(np.argmax(unresolved))

hist,bases = Counter(),Counter()
worst = (-1,None)
for n,D in enumerate(templates(),1):
    b,h,m,z = process(D)
    bases[b]+=1
    hist.update(h)
    if m>worst[0]:
        worst=(m,(D.tolist(),z))
    if n%100==0:
        print("bases processed",n,"running worst",worst,flush=True)
print("rank-seven ten-site affine cap classes",n,
      "number by exact base hole count",sorted(bases.items()))
print("all labelled extensions of representatives",sum(hist.values()),
      "histogram of upper bounds on pooled Uzero holes",sorted(hist.items()))
print("largest upper bound and template (ten double codes, extra double)",worst)
print("extensions still allowing >=11 holes",
      sum(v for k,v in hist.items() if k>=11))
```
