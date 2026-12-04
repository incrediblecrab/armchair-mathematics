```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

seeds = [
    (3,(1,3,9,0,4,13,14,15,19)),
    (4,(1,3,9,27,0,4,10,12,13)),
    (4,(1,3,9,27,0,5,10,12,13)),
    (4,(1,3,9,27,0,7,11,12,13)),
    (5,(1,3,9,27,81,0,4,10,12)),
    (5,(1,3,9,27,81,0,5,11,12)),
    (5,(1,3,9,27,81,0,0,43,95)),
    (5,(1,3,9,27,81,0,44,97,113))]
p = 3**np.arange(5)
v = np.arange(243)[:,None]//p%3
add = (((v[:,None,:]+v[None,:,:])%3)@p).astype(np.int16)
neg = ((-v%3)@p).astype(np.int16)
minus = neg[add]

def layers(seq):
    a = np.zeros((len(seq)+1,243),bool)
    a[0,0] = True
    for i,x in enumerate(seq):
        a[1:i+2] |= a[:i+1,add[neg[x]]]
    return a

def two(seq):
    m = Counter(seq)
    ts = [(x,x,x) for x in m if m[x]>=3]
    for x,y in combinations(sorted(m),2):
        z = int(minus[x,y])
        if z>y and z in m: ts.append((x,y,z))
    for j,t in enumerate(ts):
        for u in ts[j:]:
            if all(m[x]>=n for x,n in Counter(t+u).items()): return True
    return False

def configs():
    for si,(r,c) in enumerate(seeds):
        # Both extra active blocks are now doubled. Sort the two labels;
        # use the same pointwise-stabilizer normalization as for three.
        a = layers(c*2)
        h = np.flatnonzero(~a[14,neg])
        for x in h[h<=3**r]:
            r1 = r+int(x==3**r)
            for y in h[(h>=x)&(h<=3**r1)&(~a[13,minus[x,h]])]:
                R = c+(int(x),int(y))
                if not layers(R*2)[15,0] and not two(R*2):
                    yield si,R

def words(R):
    M = np.vstack((np.ones(len(R),int),v[list(R)].T))
    piv = []
    for j in range(len(R)):
        i = len(piv)
        col = np.flatnonzero(M[i:,j])
        if not len(col): continue
        k = i+col[0]
        M[[i,k]] = M[[k,i]]
        row = M[i]*M[i,j]%3
        M = (M-M[:,j,None]*row)%3
        M[i] = row
        piv.append(j)
    free = sorted(set(range(len(R)))-set(piv))
    f = np.arange(3**len(free))[:,None]//(3**np.arange(len(free)))%3
    b = np.empty((len(f),len(R)),dtype=np.int16)
    b[:,free] = f
    b[:,piv] = (-f@M[:len(piv),free].T)%3
    assert np.all(b.sum(1)%3==0) and np.all(b@v[list(R)]%3==0)
    # Choose one from each pair {b,-b}, testing sparse words first.
    b = b[1:][b[1:,free[np.zeros(1,dtype=int)][0]]>=0] if False else b[1:]
    b = b[b[np.arange(len(b)),(b!=0).argmax(1)]==1]
    return b[np.argsort((b!=0).sum(1),kind="stable")]

def deficit_vectors(n,k):
    if n==0:
        if k==0: yield ()
        return
    for x in range(min(2,k)+1):
        for t in deficit_vectors(n-1,k-x):
            yield (x,)+t

ds = list(deficit_vectors(12,5))
assert len(ds)==3432
grand = Counter()
for si,R in configs():
    n = len(R)
    b = words(R)
    opp = (-b)%3
    bits = 1<<np.arange(n)
    ones = (b==1)@bits
    twos = (b==2)@bits
    supp = ones|twos
    h = (45-b.sum(1))//3
    hh = (45-opp.sum(1))//3
    S = (((b!=0)@v[list(R)]%3)@p).astype(int)
    linked = minus[S]
    cache = {}
    def layer(mask):
        if mask not in cache:
            u = 2-((mask>>np.arange(n))&1)
            cache[mask] = layers(np.repeat(R,u))
        return cache[mask]
    good = np.all(layer(0)[h] | layer(0)[hh[:,None],linked],axis=1)
    stats = Counter()
    surviving = []
    for delta in ds:
        # First 11 capacities are 8-delta_i; last is 2-delta_11.
        d1 = sum(1<<j for j in range(n) if delta[j]==1)
        d2 = sum(1<<j for j in range(n) if delta[j]==2)
        if np.any(good & ((supp & (d1|d2))==0)):
            stats["previously certified"] += 1
            continue
        stats["retested"] += 1
        for j in range(len(b)):
            # High digits 0..2 except where low+6 exceeds capacity.
            lowmask = int((twos[j]&d1)|(supp[j]&d2))
            oppmask = int((ones[j]&d1)|(supp[j]&d2))
            cover = layer(lowmask)[h[j]] | layer(oppmask)[hh[j],linked[j]]
            if cover.all():
                stats["new certificate"] += 1
                stats["max witness support"] = max(stats["max witness support"],
                                                   int(np.sum(b[j]!=0)))
                break
        else:
            stats["uncertified"] += 1
            surviving.append(delta)
    print("seed, added labels, opposite pairs, full-capacity good pairs:",
          si,R[-2:],len(b),int(good.sum()),"results:",dict(stats),
          "first residual deficits:",surviving[:3],flush=True)
    for k in ("previously certified","retested","new certificate","uncertified"):
        grand[k] += stats[k]
print("totals for distinct sorted two-label presentations:",dict(grand))
```
