```python
from collections import Counter
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from math import comb, gcd
from random import Random

# Close the remaining finite dependency of the full-fiber reduction:
# verify alpha(D)=2^d for every quotient host of size d<=6 at n<=24.
def rot(x, s, n):
    return ((x << s) & ((1 << n)-1)) | (x >> (n-s))

def rank(vs):
    basis = {}
    for v in vs:
        while v:
            i = v.bit_length()
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)

def cyclic(n,d):
    for lo in range(1,1<<d,2):
        p = (1<<d) | lo
        x,cols = 1,[]
        for _ in range(n):
            cols.append(x)
            x <<= 1
            if x >> d:
                x ^= p
        if x == 1:
            yield tuple(cols)

def matrix(n,D,H,seed):
    d = len(D)
    fixed = {x:1<<i for i,x in enumerate(D)}
    order = [x for x in range(n) if x not in fixed]
    inc = [[i for i,h in enumerate(H) if x in h] for x in range(n)]
    initial = []
    for h in H:
        s = {0}
        for x in h:
            if x in fixed:
                s |= {z^fixed[x] for z in s}
        initial.append(s)
    rng = Random(seed)
    universe = set(range(1<<d))
    for _ in range(2048):
        spans = [s.copy() for s in initial]
        cols = [fixed.get(x,0) for x in range(n)]
        rng.shuffle(order)
        for x in order:
            choices = universe.difference(*(spans[i] for i in inc[x]))
            if not choices:
                break
            v = rng.choice(sorted(choices))
            cols[x] = v
            for i in inc[x]:
                s = spans[i]
                s |= {z^v for z in s}
        else:
            return tuple(cols)
    return None

digest = sha256()
failed = []
for d in range(1,7):
    stats = Counter()
    for n in range(d,25):
        units = [u for u in range(n) if gcd(u,n)==1]
        cc = list(cyclic(n,d))
        seen = set()
        for tail in combinations(range(1,n), d-1):
            D = (0,)+tail
            M = sum(1<<x for x in D)
            if M in seen:
                continue
            for u in units:
                E = [u*x%n for x in D]
                mask = sum(1<<x for x in E)
                seen.update(rot(mask,(-a)%n,n) for a in E)
            H = sorted({tuple(sorted((x+s)%n for x in D)) for s in range(n)})
            C = next((v for v in cc if rank(v[x] for x in D)==d),None)
            if C is None:
                C = matrix(n,D,H,713413+(1<<n)+M)
                if C is None:
                    failed.append((n,D))
                    continue
                stats["general"] += 1
            else:
                stats["cyclic"] += 1
            assert all(rank(C[x] for x in h)==d for h in H)
            stats["host ranks"] += len(H)
            digest.update((repr((n,D,C))+"\n").encode())
        assert len(seen)==comb(n-1,d-1)
    print("small quotient boundary d",d,dict(stats),flush=True)
print("uncertified:",len(failed),failed[:12],"matrix digest:",digest.hexdigest(),flush=True)

# Give a short certificate for the exceptional three-run survivor, verifying
# it on every anchored host as well as on all 165 labeled triple sums.
n,q = 25,5
D = (0,5,10,15,20,1,6,11,16)
f = {z:2*(z//q)+int(z%q!=0) for z in D}
m,E = 10,set(f.values())
cols = [1<<i for i in range(9)]+[511]
assert all(rank(cols[(x+s)%m] for x in E)==9 for s in range(m))
images,mult = {},Counter()
for t in combinations_with_replacement(D,3):
    a,b = sum(t)%n,sum(f[x] for x in t)%m
    assert images.setdefault(a,b)==b
    mult[a]+=1
phi = {}
for a in D:
    for b in D:
        x,y = (a-b)%n,(f[a]-f[b])%m
        assert phi.setdefault(x,y)==y
sizes = Counter()
for s in range(n):
    A = {(s+z)%n for z in D}.intersection(phi)
    if not A:
        continue
    a = min(A)
    shift = (phi[a]-f[(a-s)%n])%m
    assert all(phi[x]==(shift+f[(x-s)%n])%m for x in A)
    labels = [cols[phi[x]] for x in A]
    assert rank(labels)==len(A)
    sizes[len(A)] += 1
print("explicit survivor:",n,D,"->",m,tuple(f[x] for x in D),"columns",cols)
print("distinct source triple sums",len(mult),"equal unordered pairs of different triples",
      sum(comb(v,2) for v in mult.values()),"|D-D|",len(phi),
      "nonempty anchored host intersections by size",dict(sorted(sizes.items())))
```
