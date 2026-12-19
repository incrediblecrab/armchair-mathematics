```python
from itertools import combinations, product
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
    for i,t in enumerate(ts):
        for u in ts[i:]:
            if all(m[x]>=n for x,n in Counter(t+u).items()): return True
    return False

def presentations(r,c):
    s = c*2
    a = layers(s)
    h = np.flatnonzero(~a[14,neg])
    pair = ~a[13,minus]
    end = ~a[12,minus]
    for x in h[h<=3**r]:
        r1 = r+int(x==3**r)
        yy = h[(x<=h)&(h<=3**r1)&pair[x,h]]
        if not len(yy): continue
        r2 = r1+(yy==3**r1)
        valid = ((yy[:,None]<=h)&(h<=np.power(3,r2)[:,None])&
                 pair[x,h]&pair[yy[:,None],h]&end[add[x,yy][:,None],h])
        iy,iz = np.nonzero(valid)
        for y,z in zip(yy[iy],h[iz]):
            e = tuple(map(int,(x,y,z)))
            if two(s+e): continue
            opts = [(c+e,(2,)*9 + tuple(1+(j==i) for j in range(3)))
                    for i in (-1,0,1,2)]
            for w in set(e):
                if e.count(w)>=2:
                    left = list(e)
                    left.remove(w); left.remove(w)
                    opts.extend((c+(w,left[0]),(2,)*10+(b,)) for b in (1,2))
            for R,u in opts:
                seq = tuple(np.repeat(R,u))
                if not layers(seq)[15,0] and not two(seq):
                    yield R,u

def kernel(R):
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
    return b[1:],len(piv)-1

def deficit_masks(q):
    # c_i = 3 u_i + 2 - delta_i. For an omitted block set u_i=0;
    # its delta_i may also be 2, harmlessly allowing zero capacity.
    need = 3*q-61
    counts = Counter()
    for twos in range(need//2+1):
        ones = need-2*twos
        for support in combinations(range(12),twos+ones):
            mask = sum(1<<j for j in support)
            from math import comb
            counts[mask] += comb(twos+ones,twos)
    return np.array(list(counts)),np.array(list(counts.values()))
defs = {q:deficit_masks(q) for q in (21,22)}

def screen(R,u):
    n = len(R)
    b,rank = kernel(R)
    opp = (-b)%3
    support = b!=0
    S = (support@v[list(R)]%3)@p
    h = (45-b.sum(1))//3
    hh = (45-opp.sum(1))//3
    a = layers(np.repeat(R,u))
    # If T is the needed high-digit target over b, the target over -b
    # is -sum_{b_i!=0} R_i - T. This does not depend on unknown high labels.
    good = np.all(a[h] | a[hh[:,None],minus[S]],axis=1)
    bits = 1<<np.arange(n)
    contains = np.zeros(1<<n,bool)
    contains[(support[good]@bits).astype(int)] = True
    for j in range(n):
        tmp = contains.reshape(-1,2,1<<j)
        tmp[:,1] |= tmp[:,0]
    masks,weights = defs[sum(u)]
    # Vanishing on every deficient active coordinate preserves both high
    # ranges 0..u_i. No usage at all is made of an omitted twelfth label.
    live = ~contains[((1<<n)-1)&~masks]
    return rank,int(weights.sum()),int(weights[live].sum()),int(good.sum()),(
        int(masks[live][0]) if live.any() else None)

stats = Counter()
fails = {}
rankstats = Counter()
for si,(r,c) in enumerate(seeds):
    local = Counter()
    for R,u in presentations(r,c):
        rank,N,L,ng,mask = screen(R,u)
        key = (len(R),sum(u))
        rankstats[key,rank] += 1
        for k,val in zip(("configs","profiles","live configs","live profiles","no good word"),
                         (1,N,int(L>0),L,int(ng==0))):
            stats[key,k] += val
        if L:
            fails.setdefault(key, (R,u,rank,N,L,ng,mask))
        local[key] += L
    print("seed",si,"remaining marked capacity profiles",sorted(local.items()),flush=True)
print("totals",sorted(stats.items()))
print("affine ranks of active labels",sorted(rankstats.items()))
print("first failures: labels, whole triples, rank, profiles, remaining, good words, deficit mask",
      sorted(fails.items()))
```
