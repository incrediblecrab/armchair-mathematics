```python
from itertools import combinations, product
from collections import Counter
import numpy as np

def space(h):
    p = 3**np.arange(h)
    X = (np.arange(3**h)[:,None]//p%3).astype(np.int16)
    return X,p

# Rank 7: turn 4 bounded the holes of Uzero by 14. With one spare
# copy omitted, all-failure requires Sigma_3(singles)-g to lie there.
# Verify a lower bound using just six of the thirteen singleton sites.
F,p2 = space(2)
plane5 = sum(all(np.any((F[i]+F[j]+F[k])%3)
                 for i,j,k in combinations(A,3))
             for A in combinations(range(9),5))
assert plane5 == 0  # Three parallel planes therefore hold at most 12 cap sites.
X4,p4 = space(4)
frame = np.vstack((np.zeros((1,4),dtype=int),np.eye(4,dtype=int)))
sizes = Counter()
for x in X4:
    A = np.vstack((frame,x))
    if len(set(map(tuple,A)))!=6:
        continue
    sums = [tuple(A[list(t)].sum(axis=0)%3) for t in combinations(range(6),3)]
    if (0,0,0,0) not in sums:
        sizes[len(set(sums))] += 1
# A sixth point outside the affine 4-flat gives 20 different triple sums.
assert min(sizes)>14
print("rank 7: plane five-caps",plane5,
      "six-site triple-layer sizes inside the frame flat",sorted(sizes.items()),
      "outside",20,"previous universal hole bound",14,flush=True)

# Rank 6: choose a spanning nine-double base B. Enumerate every such
# base via its two affine relations. For EACH valid tenth site z find
# the exact holes A_z in the union of the five-edge spans on B+z.
# In an eleven-set B+z+w, using just the two choices of spare w,z gives
# Uzero hole bound |A_z intersect A_w| and Uplus hole bound
# |(A_z-z) intersect (A_w-w)| (translate the latter by z+w).
X,p = space(6)
add = (((X[:,None,:]+X[None,:,:])%3)@p).astype(np.int16)
neg = ((-X%3)@p).astype(np.int16)
GL = np.array([((F@np.array([[a,b],[c,d]])%3)@p2)
               for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3])
pairs = list(combinations(range(9),2))
P = np.array(pairs)
def bases():
    seen = set()
    for bars in combinations(range(17),8):
        row = tuple(b-a-1 for a,b in zip((-1,)+bars,bars+(17,)))
        if row in seen or np.any((row@F)%3):
            continue
        row = np.array(row)
        seen.update(tuple(a) for a in row[GL])
        vals = np.repeat(F,row,axis=0)
        if np.count_nonzero(vals@F[1:].T%3,axis=0).min()<4:
            continue
        u,v = next((u,v) for u,v in pairs
                   if (vals[u,0]*vals[v,1]-vals[u,1]*vals[v,0])%3)
        J = [i for i in range(9) if i not in (u,v)]
        a,b,c,d = vals[[u,v]].T.ravel()
        inv = (a*d-b*c)*np.array([[d,-b],[-c,a]])%3
        D = np.zeros((9,6),dtype=np.int16)
        D[J[1:]] = np.eye(6,dtype=np.int16)
        D[[u,v]] = (-inv@vals[J].T@D[J])%3
        assert not np.any(vals.T@D%3)
        yield (D@p).astype(np.int16)

def pm(t):
    if not t:
        yield ()
    else:
        for i in range(1,len(t)):
            for m in pm(t[1:i]+t[i+1:]):
                yield ((t[0],t[i]),)+m
M = np.array([list(pm(tuple(i for i in range(9) if i!=j))) for j in range(9)])
assert M.shape==(9,105,4,2)
def incidence(D):
    E = add[D[M[:,:,:,1]],neg[D[M[:,:,:,0]]]]
    H = np.zeros((9,105,1),dtype=np.int16)
    ok = np.ones((9,105),dtype=bool)
    for i in range(4):
        e = E[:,:,i,None]
        ok &= ~(H==e).any(axis=2)
        H = np.concatenate((H,add[H,e],add[H,neg[e]]),axis=2)
    T = np.zeros((9,729,128),dtype=bool)
    j,k = np.where(ok)
    T[j[:,None],H[j,k],k[:,None]]=True
    return np.packbits(T,axis=2,bitorder="little").view(np.uint64)

def bitset(xs):
    return sum(1<<int(i) for i in xs)

def ext_holes(D):
    T = incidence(D)
    legal = np.ones(729,dtype=bool)
    legal[D] = legal[neg[add[D[P[:,0]],D[P[:,1]]]]] = False
    ext = np.flatnonzero(legal)
    reps = np.flatnonzero(np.arange(729)<=neg)
    z = np.repeat(ext,len(reps))
    x = np.tile(reps,len(ext))
    for j in range(9):
        # y=z-d_j, H a four-edge span avoiding d_j. Coverage iff some H
        # misses y and contains at least one of x,x+y,x-y.
        y = add[z,neg[D[j]]]
        t = T[j]
        b = (t[x]|t[add[x,y]]|t[add[x,neg[y]]]) & ~t[y]
        keep = (b[:,0]|b[:,1])==0
        z,x = z[keep],x[keep]
        if not len(x):
            break
    holes = {}
    for zz,xx in zip(z.tolist(),x.tolist()):
        holes.setdefault(zz,[]).append(xx)
    out = {}
    for zz,xx in holes.items():
        vec = np.unique(np.r_[xx,neg[xx]])
        assert 0 not in vec
        out[zz] = (bitset(vec),bitset(add[vec,neg[zz]]))
    return ext,out

basehist,tenhist,elevenhist = Counter(),Counter(),Counter()
total11 = 0
worst = (-1,None)
for n,D in enumerate(bases(),1):
    ext,bad = ext_holes(D)
    basehist[len(bad)] += 1
    tenhist[0] += len(ext)-len(bad)
    tenhist.update(a.bit_count() for a,_ in bad.values())
    inset = np.zeros(729,dtype=bool)
    inset[D]=True
    total = int(np.triu(~inset[neg[add[ext[:,None],ext[None,:]]]],1).sum())
    total11 += total
    unresolved = 0
    for z,w in combinations(bad,2):
        if inset[neg[add[z,w]]]:
            continue
        a,b = bad[z]
        c,d = bad[w]
        m,k = (a&c).bit_count(),(b&d).bit_count()
        if m or k:
            unresolved += 1
            elevenhist[m,k] += 1
            if max(m,k)>worst[0]:
                worst = (max(m,k),(D.tolist(),z,w,m,k))
    elevenhist[0,0] += total-unresolved
print("rank 6 spanning nine-site affine cap classes",n,
      "by number of non-full tenth extensions",sorted(basehist.items()))
print("tenth extensions by exact hole count",sorted(tenhist.items()))
print("legal unordered extension pairs across representatives",total11,
      "two-spare upper bounds (holes Uzero, holes Uplus)",sorted(elevenhist.items()))
print("worst unresolved example (base, z, w, bounds)",worst,flush=True)
```
