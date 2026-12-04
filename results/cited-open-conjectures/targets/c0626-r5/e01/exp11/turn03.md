```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

# Exhaust every tagging of the projected-12-free signed template from turn 2.
F = list(product(range(3), repeat=2))
Z = F[1:]
W = [tuple((a*x+b*y)%3 for x,y in Z) for a,b in F]
c = [(5,0),(0,2),(0,2),(0,0),(0,1),(2,0),(0,2),(5,5)]
single = [0,1,2,4,5,6]
live = [w for w in W if all(any((p-n)%3==r for p in range(a+1)
                                   for n in range(b+1))
                             for (a,b),r in zip(c,w))]
assert len(live)==2 and live[0]==(0,)*8 and live[1][7]==0
print("feasible words",live,flush=True)

# Normalize each occupied signed type by an independent cyclic tag shift;
# keep all inequivalent multisets of its indexed terms. On projected-zero
# subsets the six single-sign offsets contribute 0 on word 0, and just one
# arbitrary offset d on the other live word. On coordinate 7, p=n mod 3,
# so its two offsets contribute just e*n. These reductions preserve counts.
def reps(n):
    return [t for t in combinations_with_replacement(range(3),n)
            if t==min(tuple(sorted((v+a)%3 for v in t)) for a in range(3))]
def indexed(tags):
    D = Counter({(0,0):1})
    for t in tags:
        D += Counter({(i+1,(h+t)%3):v for (i,h),v in D.items()})
    return D

hist = {n:[(t,indexed(t)) for t in reps(n)] for n in (1,2,5)}
rights, rdesc = [], []
for (tp,A),(tn,B),e in product(hist[5],hist[5],range(3)):
    R = np.zeros((11,3),dtype=np.int64)
    for (p,h),v in A.items():
        for (n,j),z in B.items():
            if (p-n)%3==0:
                R[p+n,(h+j+e*n)%3] += v*z
    rights.append(R)
    rdesc.append((tp,tuple((x+e)%3 for x in tn)))
R = np.array(rights)
extra = list(combinations_with_replacement(range(3),5))
Q = np.zeros((18,len(extra)),dtype=np.int64)
for j,b in enumerate(extra):
    for (i,h),v in indexed(b).items():
        Q[3*(5-i)+(-h)%3,j] += v
assert all(Q[6,j]>0 for j in range(len(extra))) # a zero-tag triple

trips = [(a,b,36-a-b) for a in range(25) for b in range(a,25)
         if b<=36-a-b<=24]
trips.sort(key=lambda t:(max(t)-min(t),t))
least = 10**30
zeros = padfails = templates = 0
minPads = Counter()
for H in product(*(hist[sum(c[i])] for i in single)):
    for d in range(3):
        L = Counter()
        for w in live:
            A = Counter({(0, d if any(w) else 0):1})
            for i,(_,D) in zip(single,H):
                s = 1 if c[i][0] else -1
                B = Counter()
                for (k,h),v in A.items():
                    for (l,t),z in D.items():
                        if (s*l)%3==w[i]:
                            B[k+l,(h+t)%3]+=v*z
                A=B
            L.update(A)
        P=np.zeros((len(R),25,3),dtype=np.int64)
        for (l,h),v in L.items():
            P[:,l:l+11,:] += v*np.roll(R,h,axis=2)
        assert not P[:,12,:].any()
        counts=P[:,10:16,:].reshape(len(R),18) @ Q
        templates+=len(R)
        zeros+=int((counts==0).sum())
        if int(counts.min())<least:
            ri,qi=map(int,np.unravel_index(counts.argmin(),counts.shape))
            least=int(counts[ri,qi])
            # Realize d on the unique one-term coordinate, always taken on
            # the nonzero word. All other single-sign offsets are zero.
            tags=[tuple((h+(d if i==4 else 0))%3 for h in T)
                  for i,(T,_) in zip(single,H)]
            witness=(tags,rdesc[ri],extra[qi])
            winP=P[ri].copy()
        # A (36,0) point of P^3 pads m by three. Certify via exact support
        # rather than exponentiating polynomials or sampling m.
        S=P>0
        todo=np.ones(len(R),dtype=bool)
        for a,b,k in trips:
            if not todo.any():
                break
            ok=np.zeros(len(R),dtype=bool)
            for x,y in product(range(3),repeat=2):
                ok |= S[:,a,x] & S[:,b,y] & S[:,k,(-x-y)%3]
            minPads[a,b,k]+=int((todo & ok).sum())
            todo &= ~ok
        padfails+=int(todo.sum())
print("normalized block templates",templates,"block x extras",templates*len(extra))
print("N15 zeros",zeros,"minimum",least,"minimizer (single tags in index order 0,1,2,4,5,6; last +/-; extras)",witness)
print("minimizer P nonzero rows: length, (counts by tag)",[(i,v.tolist()) for i,v in enumerate(winP) if v.any()])
print("blocks without (36,0) in P^3",padfails,"first padding triples",{k:v for k,v in minPads.items() if v})
```
