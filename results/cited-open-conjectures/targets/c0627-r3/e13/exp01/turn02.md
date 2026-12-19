```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np

rng = np.random.default_rng(311735)
P = np.array([(i % 3, i // 3) for i in range(9)], dtype=np.int16)
def enc(x):
    return x[..., 0] % 3 + 3*(x[..., 1] % 3)

hole = np.ones((5,)*9, dtype=bool)
for Q in combinations_with_replacement(range(9), 4):
    if not np.any(P[list(Q)].sum(axis=0) % 3):
        c = Counter(Q)
        hole[tuple(slice(c[i], None) for i in range(9))] = False
bars = np.array(list(combinations(range(23), 8)), dtype=np.int8)
profiles = np.diff(np.pad(bars, ((0,0),(1,1)),
                          constant_values=((-1,23),(-1,23))), axis=1)-1
bad = profiles[hole[tuple(np.minimum(profiles, 4).T)]]
perms = np.array([enc(P @ np.array([[a,c],[b,d]]))
                  for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3])
seen, reps = set(), []
for row in bad:
    r = tuple(map(int,row))
    for j in np.flatnonzero(row >= 2).tolist():
        if (r,j) not in seen:
            reps.append((row.copy(),j))
            seen.update((tuple(z.tolist()),int(np.flatnonzero(p==j)[0]))
                        for p,z in zip(perms,row[perms]))
assert len(reps)==198

def pm(t):
    if not t:
        yield ()
    else:
        for i in range(1,len(t)):
            for rest in pm(t[1:i]+t[i+1:]):
                yield ((t[0],t[i]),)+rest
matches, spare = [], []
for s in range(11):
    for m in pm(tuple(i for i in range(11) if i!=s)):
        matches.append(m)
        spare.append(s)
M = np.array(matches)
spare = np.array(spare)
I = np.arange(len(M))
assert len(M)==10395

def capok(x, old):
    return x not in old and all(tuple((-np.array(y)-x)%3) not in old for y in old)

def make_d(h,j,rs):
    # First five pairs have differences e_1,...,e_5. The condition for
    # marked target zero is sum_i pi(a_i) = sigma(R) in F_3^2.
    delta = (P[rs]-5*P[j])%3
    for attempt in range(1000):
        if h==6:
            v = delta if np.any(delta) else P[rng.integers(1,9)]
            dev = rng.integers(0,3,size=(4,1))*v
        else:
            dev = rng.integers(0,3,size=(4,2))
        dev = np.vstack((dev,delta-dev.sum(axis=0)))%3
        rank2 = any((x[0]*y[1]-x[1]*y[0])%3 for x,y in combinations(dev,2))
        if not np.any(dev) or rank2 != (h==7):
            continue
        residues = (dev+P[j])%3
        old = {tuple([0]*5+P[j].tolist())}
        points = []
        for i,res in enumerate(residues):
            for _ in range(500):
                a = np.r_[rng.integers(0,3,5),res]
                b = a.copy()
                b[i] = (b[i]+1)%3
                if capok(tuple(a),old) and capok(tuple(b),old|{tuple(a)}):
                    old.update((tuple(a),tuple(b)))
                    points += [a,b]
                    break
            else:
                break
        if len(points)==10:
            return np.array(points+[[0]*5+P[j].tolist()],dtype=np.int16)
    raise RuntimeError("no double lift")

def kernels(D):
    # Columns of A are quotient functionals. Annihilate each edge in
    # turn; a dependent fifth edge (or earlier edge) invalidates the row.
    A = np.tile(np.eye(7,dtype=np.int16),(len(M),1,1))
    good = np.ones(len(M),dtype=bool)
    for i in range(5):
        d = D[M[:,i,1]]-D[M[:,i,0]]
        v = (d[:,None,:] @ A)[:,0,:]%3
        piv = (v!=0).argmax(axis=1)
        good &= v.any(axis=1)
        pivot_col = A[I,:,piv]*v[I,piv,None]
        A = (A-pivot_col[:,:,None]*v[:,None,:])%3
    A = A[good]
    cols = np.nonzero(A.any(axis=1))[1].reshape(-1,2)
    B = np.take_along_axis(A,cols[:,None,:],axis=2)
    keys, weights = np.unique(np.column_stack((spare[good],B.reshape(-1,14))),
                              axis=0,return_counts=True)
    return keys[:,0],keys[:,1:].reshape(-1,7,2).astype(np.int16),weights

def make_s(D,row,j):
    counts = row.copy()
    counts[j] -= 2
    old = set(map(tuple,D))
    out = []
    for c in np.repeat(np.arange(9),counts):
        for _ in range(2000):
            x = tuple(rng.integers(0,3,size=5).tolist()+P[c].tolist())
            if capok(x,old):
                out.append(x)
                old.add(x)
                break
        else:
            raise RuntimeError("no singleton lift")
    assert len(old)==24
    return np.array(out,dtype=np.int16)

def test(D,S,data):
    s,B,w = data
    # The true omission target is pi(g+d), g=sum of the 24 distinct
    # sites and d=spare double. Translate R by minus that target.
    g = (S.sum(axis=0)+D.sum(axis=0))%3
    t = ((g+D[s])[:,None,:] @ B)%3
    sing = enc((S @ B)-t)
    extra = enc((D[s,None,:] @ B)-t)
    idx = np.column_stack((sing,extra,extra))+9*np.arange(len(s))[:,None]
    counts = np.bincount(idx.ravel(),minlength=9*len(s)).reshape(-1,9)
    fail = hole[tuple(np.minimum(counts,4).T)]
    return int(w[~fail].sum()),int(w.sum())

def indexed(D,S):
    A = np.zeros((22,)+(3,)*7,dtype=np.int64)
    A[(0,)*8]=1
    for x in np.concatenate((D,D,S)):
        A[1:] += np.roll(A[:-1],tuple(map(int,x)),axis=tuple(range(1,8)))
    return int(A[(21,)+(0,)*7])

print("rank-5 feasible marked orbits:",
      sum(not np.any((row@P-5*P[j])%3) for row,j in reps),flush=True)
for h in (6,7):
    cache = {}
    total_good = total_ind = survivors = 0
    best = None
    for ix,(row,j) in enumerate(reps):
        rs = int(enc(row@P))
        key = (j,rs)
        if key not in cache:
            D = make_d(h,j,rs)
            cache[key] = (D,kernels(D))
        D,data = cache[key]
        S = make_s(D,row,j)
        assert not np.any((S.sum(axis=0)+D.sum(axis=0)+D[-1])[-2:]%3)
        ok,n = test(D,S,data)
        assert ok<n  # The seeded independent matching must fail.
        total_good += ok
        total_ind += n
        if best is None or ok*best[1]<best[0]*n:
            best = (ok,n,ix,D,S)
        if ok==0:
            survivors += 1
            print("ALL MATCHINGS FAIL",h,ix,"N21",indexed(D,S),
                  "D",D.tolist(),"S",S.tolist(),flush=True)
    ok,n,ix,D,S = best
    print("rank",h,"cap lifts",len(reps),"distinct double templates",len(cache),
          "successful/independent",total_good,total_ind,"all-fail lifts",survivors,
          "smallest success fraction",(ok,n),"orbit index",ix,
          "unrestricted indexed N21 for that lift",indexed(D,S),flush=True)
    print("least-fraction lift: base-3 site codes, first coordinate least significant;",
          "D",(D@(3**np.arange(7))).tolist(),"S",(S@(3**np.arange(7))).tolist(),flush=True)
```
