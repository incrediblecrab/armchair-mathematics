```python
from itertools import product, combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
import time
import numpy as np

# Test actual total-85 tables, not lower boxes of total 74.
# Four thin columns are all 2; the first two columns have total 53.
@lru_cache(None)
def comp(s, caps):
    if not caps:
        return ((),) if s == 0 else ()
    return tuple((a,)+b for a in range(max(0,s-sum(caps[1:])),min(s,caps[0])+1)
                 for b in comp(s-a,caps[1:]))

def canonical(p):
    return min(tuple(sorted(p)), tuple(sorted((b,a) for a,b in p)))

orbits = Counter()
for d in comp(11,(6,)*8):
    orbits[canonical(tuple((8-d[i],8-d[i+1]) for i in range(0,8,2)))] += 15
assert sum(orbits.values()) == 437760

def digits(n):
    return np.array([[(v//3**i)%3 for i in range(n)] for v in range(3**n)],dtype=int)

def spaces(n,k):
    # All linear k-spaces in F_3^n, as lists of all their points.
    coef = digits(k)
    w = 3**np.arange(n)
    out = []
    for piv in combinations(range(n),k):
        free = [(i,j) for i in range(k) for j in range(piv[i]+1,n) if j not in piv]
        for vals in product(range(3),repeat=len(free)):
            b = np.zeros((k,n),dtype=int)
            for i,j in enumerate(piv):
                b[i,j] = 1
            for (i,j),v in zip(free,vals):
                b[i,j] = v
            out.append((coef@b%3)@w)
    return np.array(out)

R,C = digits(3),digits(5)
wr,wc = 3**np.arange(3),3**np.arange(5)
rn,cn = (-R%3)@wr,(-C%3)@wc
projected = {d:spaces(5,d) for d in (1,2,3)}
kernels = {}
for d in range(4):
    kernels[d] = []
    for W in spaces(3,3-d):
        cosets = np.unique(np.sort(((R[:,None,:]+R[W])%3)@wr,axis=1),axis=0)
        masks = ((1<<cosets).sum(axis=1))
        kernels[d].append((int((1<<W).sum()),masks))

M = np.array([[(i>>k)&1 for k in range(4)] for i in range(1,15)])
thin = [(v, sorted(set(permutations(v)))) for v in combinations_with_replacement(range(3),4)]
def realized(p):
    x = np.array([[a,b,2,2,2,2] for a,b in p])
    rs = np.array(comp(15,tuple(map(int,x.sum(1)//3))))
    rid = (rs[:,:3]%3)@wr
    req = 3*rs@M.T
    caps = M@x
    top = x[:,:2].sum(0)//3
    h = np.zeros((243,27),dtype=bool)
    for v,perms in thin:
        rem = 15-sum(v)
        tailids = (np.array(perms)@wc[1:])
        for a in range(max(0,rem-top[1]),min(rem,top[0])+1):
            c = 3*np.array((a,rem-a)+v)
            ok = (req <= np.minimum(caps,c).sum(axis=1)).all(axis=1)
            if ok.any():
                h[np.ix_(a%3+tailids,rid[ok])] = True
    return h

def sieve(h):
    # In a kernel 3-space, W is the intersection with row space and
    # P the projection onto column space. Over each p in P the fiber
    # is one W-coset. If every W-coset hits at p (allowing negation),
    # then no graph over P with this W can avoid the attained margins.
    h = h | h[cn[:,None],rn]
    bits = h@(1<<np.arange(27))
    left = [0]*4
    for d,groups in kernels.items():
        for W, masks in groups:
            if bits[0]&W:
                continue
            if d == 0:
                left[0] += 1
                continue
            complete = ((bits[:,None]&masks)!=0).all(axis=1)
            left[d] += int((~complete[projected[d]].any(axis=1)).sum())
    return tuple(left)

start = time.monotonic()
totals, patterns = Counter(), Counter()
examples = {}
for i,(p,mult) in enumerate(sorted(orbits.items())):
    h = realized(p)
    left = sieve(h)
    key = tuple(j for j,n in enumerate(left) if n)
    totals[not key] += mult
    patterns[key] += 1
    if key not in examples:
        examples[key] = (p,mult,int(h.sum()),left)
        print("first pattern",key,"fat column pairs / orbit size / residues / surviving (W,P):",
              examples[key],flush=True)
    if time.monotonic()-start > 245:
        break
print("processed orbits",i+1,"of",len(orbits),"labelled",sum(totals.values()),
      "proved for ALL additive C9^5 labels",totals[True],
      "unresolved",totals[False],"orbit patterns",dict(patterns))
```
