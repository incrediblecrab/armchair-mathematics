```python
from itertools import permutations, product
from collections import Counter
from math import gcd

# Remove the dependence of the order-two collision step on the earlier
# all-moduli d<=9 searches. Under an order-two quotient, occupied
# order-three fibers merge in disjoint pairs. Compute just the smaller
# mixed profiles actually needed for this ten-point hypothesis.
hard = (3,3,2,1,1)
def mixed(s):
    return 2 in s and 1 in s

def reductions(s):
    if not s:
        yield (), ()
        return
    a = s[0]
    for Q,R in reductions(s[1:]):
        yield (a,)+Q, R
    for i,b in enumerate(s[1:],1):
        for Q,R in reductions(s[1:i]+s[i+1:]):
            for overlap in range(max(0,a+b-3),min(a,b)+1):
                yield (a+b-overlap,)+Q, ((overlap,)+R if overlap else R)

todo, seen = [hard], {hard}
while todo:
    s = todo.pop()
    for Q,R in reductions(s):
        for block in (Q,R):
            p = tuple(sorted(block,reverse=True))
            if mixed(p) and p not in seen:
                seen.add(p)
                todo.append(p)
aux = sorted(seen-{hard})
assert all(len(p)<=4 and sum(p)<10 for p in aux)
print("mixed order-two auxiliary profiles:",aux,flush=True)

# For m<=4 representatives, every quotient shift-label equality is
# a sum of <=3 oriented roots. Root minors have magnitude <=1.
# Thus independent rank-r rows have minors <=3**r<=27, whether
# h is retained as a separate generator or absent (ordinary blocks).
# Sweep all odd quotient cores through 27, even for ranks below three.
def shapes(q,s):
    m = len(s)
    if q<m:
        return
    used = set()
    units = [u for u in range(q) if gcd(u,q)==1]
    for tail in permutations(range(1,q),m-1):
        x = (0,)+tail
        if x in used or gcd(q,*x)!=1:
            continue
        if any(s[i]==s[i+1] and x[i]>x[i+1] for i in range(m-1)):
            continue
        for anchor in (x[i] for i in range(m) if s[i]==s[0]):
            for u in units:
                used.add(tuple(v for _,v in sorted(
                    (-z,u*(a-anchor)%q) for z,a in zip(s,x))))
        yield x

def rotate(x,t,n):
    return ((x<<t)&((1<<n)-1)) | (x>>(n-t))

def test(n,D):
    d = len(D)
    target = (1<<d)+1
    allbits = (1<<n)-1
    negative = sum(1<<((-x)%n) for x in D)
    masks = [allbits]
    for x in D:
        p = rotate(negative,x,n)
        masks += [a&p for a in masks]
    freq = Counter(a.bit_count() for a in masks)
    assert 0 not in freq
    # If there is no pair after downward closure, anchoring a singleton
    # gives <=1+|D-D| <= 2^d. Otherwise a minimum mask can be chosen
    # on a hole containing a pair, even for a periodic block at k=d.
    rmax = max(((rotate(negative,t,n)&negative).bit_count()
                for t in range(1,n)),default=0)
    ks = {k for k in range(2,rmax+1)
          if k*sum(v for j,v in freq.items() if j>=k)-4*(k-1)>=target}
    if not ks:
        return 0,None
    # Translate the local masks. A hole with j placements was counted
    # in j blocks, so divide each incidence weight by j.
    local = Counter(masks)
    inc = Counter()
    for a,v in local.items():
        for t in range(n):
            inc[rotate(a,t,n)] += v
    assert all(v%a.bit_count()==0 for a,v in inc.items())
    weight = {a:v//a.bit_count() for a,v in inc.items()}
    anchors = {min(rotate(p,t,n) for t in range(n)) for p in local
               if p.bit_count() in ks}
    for a in anchors:
        k = a.bit_count()
        pool = [(p,v) for p,v in weight.items() if p&a and p.bit_count()>=k]
        while sum(v for _,v in pool)>=target:
            keep = [(p,v) for p,v in pool
                    if sum(w for b,w in pool if b&p)>=target]
            if not any(p==a for p,_ in keep):
                break
            if len(keep)==len(pool):
                return 1,(n,tuple(sorted(D)),a,len(pool),sum(v for _,v in pool))
            pool = keep
    return 1,None

def sweep(s,vertical):
    count = pruned = 0
    unresolved = []
    for q in range(1,28,2):
        for x in shapes(q,s):
            if vertical:
                partial = [i for i,z in enumerate(s) if z<3]
                lifts = product(range(3),repeat=len(partial)-1)
            else:
                lifts = [()]
            for offsets in lifts:
                if vertical:
                    v = dict(zip(partial,(0,)+offsets))
                    D = [a+q*((v.get(i,0)+j)%3)
                         for i,(a,z) in enumerate(zip(x,s)) for j in range(z)]
                    n = 3*q
                else:
                    n,D = q,x
                p,r = test(n,D)
                count += 1
                pruned += p
                if r:
                    unresolved.append(r)
    print("order-three" if vertical else "ordinary",s,
          "lifts / needing mask test / unresolved:",count,pruned,len(unresolved),
          "first unresolved:",unresolved[:2],flush=True)

# Ordinary blocks of size <=4 are precisely what the two fiber encoders
# need, also for every pure auxiliary profile. Empty blocks are trivial.
for d in range(1,5):
    sweep((1,)*d,False)
for s in aux:
    sweep(s,True)
```
