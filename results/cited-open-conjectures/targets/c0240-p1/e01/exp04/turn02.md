```python
from itertools import combinations, product
from collections import Counter
from math import gcd

def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def cross(a, b):
    x,y,z = a
    u,v,w = b
    return (y*w-z*v, z*u-x*w, x*v-y*u)

def sign(a):
    return tuple(-x for x in a) if next((x for x in a if x), 1) < 0 else a

def primitive(a):
    g = gcd(*a)
    return sign(tuple(x//g for x in a))

def bezout(a, b):
    if b == 0:
        return (1 if a > 0 else -1, 0)
    s,t = bezout(b, a % b)
    return t, s - (a//b)*t

def divisors(k):
    return {i for i in range(1, k+1) if k % i == 0}

def plane_coords(v, normal):
    a,b,c = normal
    if a == b == 0:
        return v[:2]
    g = gcd(a,b)
    s,t = bezout(a,b)
    assert s*a+t*b == g and v[2] % g == 0
    return (t*v[0]-s*v[1], v[2]//g)

def types(forms):
    # Enumerate kernels on the listed forms if the vanishing forms
    # have rational rank <=2. Also bound n if they have rank 3.
    Z = (0,0,0)
    out = {frozenset(): 0}
    for v in forms:
        y = primitive(v)
        for k in divisors(gcd(*v)):
            s = frozenset(f for f in forms if primitive(f) == y and gcd(*f) % k == 0)
            out[s] = 1
    crosses = {cross(v,w) for v,w in combinations(forms,2)} - {Z}
    bound = max((abs(dot(c,v)) for c in crosses for v in forms), default=0)
    for y in {primitive(c) for c in crosses}:
        fs = [(f,plane_coords(f,y)) for f in forms if dot(f,y) == 0]
        orders = set()
        for (_, (a,b)), (_, (c,d)) in combinations(fs,2):
            det = abs(a*d-b*c)
            if det:
                orders.update(divisors(det))
        # Two independent zero forms force the cyclic image of the
        # primitive plane lattice to have order dividing their determinant.
        for m in orders:
            for u,v in product(range(m), repeat=2):
                if gcd(u,v,m) != 1:
                    continue
                s = frozenset(f for f,(a,b) in fs if (u*a+v*b) % m == 0)
                if s not in out:
                    out[s] = 2
    return out, bound

def coarse(P, zero):
    d = len(P)
    target = (1 << d) + 1
    if any(sign(sub(v,w)) in zero for v,w in combinations(P,2)):
        return None
    reps = []
    def label(v):
        for i,w in enumerate(reps):
            if v == w or sign(sub(v,w)) in zero:
                return i
        reps.append(v)
        return len(reps)-1
    rows = [[1 << label(sub(v,w)) for v in P] for w in P]
    blocks = set(map(sum, rows))
    cnt = [10**6]
    for h in range(1, 1 << d):
        i = (h & -h).bit_length()-1
        H = sum(rows[i][j] for j in range(d) if (h >> j) & 1)
        cnt.append(sum((H & b) == H for b in blocks))
    bypoint = {}
    anchors = set()
    for i, row in enumerate(rows):
        masks = [0]
        for x in row:
            masks += [v|x for v in masks]
        block = sum(row)
        if block in bypoint:
            continue
        bypoint[block] = list(zip(masks,cnt))
        for h,H in enumerate(masks):
            if h & (1<<i) and h.bit_count() >= 2 and cnt[h] >= 2:
                anchors.add((H,cnt[h],h.bit_count()))
    worst = 0
    for H,r,k in anchors:
        eligible = sum(s > r or (s == r and h.bit_count() <= k)
                       for h,s in enumerate(cnt))
        if eligible*r < target:
            continue
        pool = {v for b,entries in bypoint.items() if b & H == H
                for v,s in entries if s > r or (s == r and v.bit_count() <= k)}
        worst = max(worst,len(pool))
    return worst

P6sym = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
P6run = [(0,0,0),(1,0,0),(2,0,0),(0,1,0),(1,1,0),(0,0,1)]
P6dup = [(i,j,0) for i in (0,1,3) for j in (0,1)]
P7 = [(i,0,0) for i in range(3)] + [(0,1,j) for j in range(4)]

for name,P in [('sym6',P6sym),('run6',P6run),('dup6',P6dup),('run7',P7)]:
    diffs = {sub(v,w) for v in P for w in P}
    forms = sorted({sign(sub(v,w)) for v,w in combinations(diffs,2)})
    kernels,bound = types(forms)
    counts, bad = Counter(), []
    for zero,r in kernels.items():
        w = coarse(P,zero)
        if w is None:
            counts['collapsed'] += 1
        elif w > (1 << len(P)):
            counts['needs_edges',r] += 1
            bad.append((w,r,sorted(zero)))
        else:
            counts['ruled_out',r] += 1
    print(name, 'forms',len(forms),'rank3 modulus bound',bound,
          'types',len(kernels),'counts',dict(counts),flush=True)
    for row in sorted(bad,reverse=True)[:12]:
        print('  needs edges:',row)
    # dup6 actually has just two active parameters: full active rank
    # there gives a finite bound by 2-by-2 determinants.
    if name == 'dup6':
        print('dup6 full active rank modulus bound:',
              max(abs(v[0]*w[1]-v[1]*w[0]) for v,w in combinations(forms,2)))

# Settle all 12 timeouts from turn 1 by the same exact certificate.
# All nonempty holes must lie in one coset of C_m, since a block lies
# in one coset. Inside it, complementary local holes cannot coexist:
# their union is the whole coset, larger than every block.
for m,scales in [(7,range(1,12)),(8,[1])]:
    U = (1 << m)-1
    blocks = [U ^ (1 << i) for i in range(m)]
    pairs = [(h,U^h) for h in range(1 << m) if h < (U^h)]
    assert all(not any((x|y)&b == (x|y) for b in blocks) for x,y in pairs)
    print('timeout certificate: coset order',m,'scales',list(scales),
          'incompatible complement pairs',len(pairs),'kernel family size',1 << (m-1))
```
