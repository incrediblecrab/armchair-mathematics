```python
from functools import cache
from itertools import product, combinations_with_replacement
from collections import Counter, defaultdict
import numpy as np

P = [(i % 3, i // 3) for i in range(9)]
plus = [[(a+c)%3 + 3*((b+d)%3) for c,d in P] for a,b in P]
minus = [(-a)%3 + 3*((-b)%3) for a,b in P]
add = np.array(plus)
neg = np.array(minus)
U = [1 << (5*i) for i in range(9)]
guard = 16*sum(U)

aff = [tuple((a+x*u+y*s)%3 + 3*((b+x*v+y*t)%3) for x,y in P)
       for a,b in P for u,v in P for s,t in P if (u*t-v*s)%3]
anchor = defaultdict(list)
for perm in aff:
    anchor[perm[:2]].append(perm)

def hist(h=(), n=23):
    i = len(h)
    if i == 9:
        if n == 0 and not any(tuple(h[k] for k in p) > h
            for a in range(9) for b in range(9)
            if a != b and (h[a],h[b]) == h[:2] for p in anchor[a,b]):
            yield h
        return
    cap = 8 if not i else h[0] if i == 1 else h[1] if i <= 3 else h[3]
    for v in range(min(n,cap)+1):
        if n-v <= (8-i)*(v if i in (0,1,3) else cap):
            yield from hist(h+(v,), n-v)

T = [U[i]+U[j]+U[k] for i,j,k in combinations_with_replacement(range(9),3)
     if plus[plus[i][j]][k] == 0]

# Independent packing oracle. Seven zero blocks must contain at least five
# pure ordinary triples: otherwise even six pure blocks cost >=24 pairs.
# After removing five, check ALL disjoint subsets of eight remaining pairs
# and one quadruple, not a precomputed list of sextuple types.
@cache
def forbidden(E, depth):
    if depth:
        mask = 0
        for t in T:
            if ((guard+E-t)&guard) == guard:
                mask |= forbidden(E-t,depth-1)
                if mask == 511:
                    break
        return mask
    terms = [i for i in range(9) for _ in range((E >> (5*i)) & 31)]
    assert len(terms) == 8
    sums = [0]*256
    pure = []
    for m in range(1,256):
        b = m & -m
        sums[m] = plus[sums[m-b]][terms[b.bit_length()-1]]
        if m.bit_count()%3 == 0 and sums[m] == 0:
            pure.append(m)
    mask = 0
    for m in pure:
        free = 255^m
        b = free
        while b:
            k = b.bit_count()%3
            if k == 0 and sums[b] == 0:
                return 511
            if k == 1:
                mask |= 1 << minus[sums[b]]
            b = (b-1)&free
    return mask

# Independent coefficient oracle: actual cyclic group-ring convolution,
# not the truncated polynomial evaluator used in earlier runs.
def ring(h):
    d = np.zeros((9,9,9),dtype=np.int8)
    d[0,0,0] = 1
    for (x,y),n in zip(P,h):
        for _ in range(n):
            d = (d - np.roll(d,(x,y,1),axis=(0,1,2)))%3
    return d

@cache
def legal(h):
    if max(h)>8:
        return 0
    banned = forbidden(sum(n*e for n,e in zip(h,U)),5)
    if banned == 511:
        return 0
    d = ring(h)
    return sum(1<<j for j,(x,y) in enumerate(P) if not (banned>>j&1)
               and (int(d[0,0,0])-int(d[-x,-y,-2]))%3 == 1)

A = np.array([[(i&j).bit_count()%2 for i in range(1,8)]
              for j in range(1,8)],dtype=np.int16)
# Invert the incidence matrix by elimination, rather than assuming an
# inverse formula or reducing singleton assignments by a Fano symmetry.
M = np.column_stack((A,np.eye(7,dtype=np.int16)))
for j in range(7):
    k = next(k for k in range(j,7) if M[k,j]%3)
    M[[j,k]] = M[[k,j]]
    M[j] = M[j]*M[j,j]%3
    for k in range(7):
        if k != j:
            M[k] = (M[k]-M[k,j]*M[j])%3
inv = M[:,7:]
assert np.array_equal(A@inv%3,np.eye(7))

H = list(hist())
masks = [(h,legal(h)) for h in H]
initial = Counter(m.bit_count() for h,m in masks)
print("histograms by allowed-quadruple count (independent oracles):", sorted(initial.items()),flush=True)
assignments = 0
bad_sites = Counter()
for h,mask in masks:
    if not mask:
        continue
    Q = np.array(list(product([j for j in range(9) if mask>>j&1],repeat=7)))
    X = (Q%3@inv.T)%3 + 3*((Q//3@inv.T)%3)
    assert np.array_equal((X%3@A.T)%3 + 3*((X//3@A.T)%3),Q)
    total = (X%3).sum(1)%3 + 3*((X//3).sum(1)%3)
    triple = add[total[:,None],neg[Q]]
    assignments += len(Q)
    rows = np.arange(len(Q))
    failed = np.zeros(len(Q),dtype=int)
    for p,n in enumerate(h):
        if not n:
            continue
        g = list(h)
        g[p] -= 1
        d = ring(g)
        bil = np.array([[(int(d[0,0,0])-int(d[-a,-b,-2])-int(d[-c,-e,-2])
                          +int(d[-a-c,-b-e,-4]))%3 == 1
                         for c,e in P] for a,b in P])
        # Label zero: the other quadruple is the complement triple plus
        # one endpoint. Both endpoints must work for all seven choices.
        ok = np.column_stack([bil[Q,add[triple,y]].all(1) for y in range(9)])
        mate = add[p,neg]
        possible = (ok & ok[:,mate]).any(1)

        # Label r != 0: swap each endpoint with that label's singleton.
        # Test all seven quad sums against the independently recomputed
        # legal mask of the altered histogram.
        masks_after = []
        for delta in range(9):
            b = plus[p][minus[delta]]
            g[b] += 1
            masks_after.append(legal(tuple(g)))
            g[b] -= 1
        for r in range(7):
            x = X[:,r]
            by_delta = np.column_stack([
                ((m >> np.where(A[:,r],add[Q,delta],Q))&1).all(1)
                for delta,m in enumerate(masks_after)])
            by_endpoint = by_delta[rows[:,None],add[neg[x,None],np.arange(9)]]
            possible |= (by_endpoint & by_endpoint[:,mate]).any(1)
        failed += ~possible
    bad_sites.update(map(int,failed))

print("labeled singleton assignments (per canonical histogram):",assignments)
print("number of impossible occupied pair sites : assignments:",sorted(bad_sites.items()))
print("residual assignments passing all necessary tests:",bad_sites[0])
```
