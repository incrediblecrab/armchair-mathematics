```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from hashlib import sha256
import random

triples = list(combinations_with_replacement(range(9), 3))
pairs = list(combinations_with_replacement(range(9), 2))

def signature(D, n, indices):
    classes = {}
    return tuple(classes.setdefault(sum(D[i] for i in I) % n, len(classes))
                 for I in indices)

def check_transfer(D, n, E, m):
    assert len(set(D)) == len(set(E)) == 9
    images = {}
    for I in triples:
        a = sum(D[i] for i in I) % n
        b = sum(E[i] for i in I) % m
        assert images.setdefault(a, b) == b

matrices = {}
def certify(E, m):
    key = m, tuple(sorted(E))
    if key in matrices:
        return
    hosts = sorted({tuple(sorted((x+s) % m for x in E)) for s in range(m)})
    inc = [[i for i,H in enumerate(hosts) if x in H] for x in range(m)]
    rng = random.Random((1 << m) + sum(1 << x for x in E))
    for _ in range(3000):
        spans = [{0} for H in hosts]
        cols = [0]*m
        order = list(range(m))
        rng.shuffle(order)
        for x in order:
            bad = set().union(*(spans[i] for i in inc[x]))
            if len(bad) == 512:
                break
            v = rng.randrange(1,512)
            while v in bad:
                v = rng.randrange(1,512)
            cols[x] = v
            for i in inc[x]:
                s = spans[i]
                s.update([u ^ v for u in s])
        else:
            for H in hosts:
                s = {0}
                for x in H:
                    s |= {u ^ cols[x] for u in s}
                assert len(s) == 512
            matrices[key] = tuple(cols)
            return
    raise RuntimeError(("matrix search exhausted", key))

# Account for every positive model from turn 2 by matching its labeled
# pair signature and independently checking all its labeled triple sums.
# With n=5q, the two occupied q-residue classes have order-5 fibers.
examples = {
    (5,3,1): [(1,16), (1,21)],
    (5,2,2): [(1,16), (1,11)],
    (4,4,1): [(1,20), (1,21)],
    (4,3,2): [(1,16)],
}
def runs(L, q, x, y, n):
    return tuple((start+j*q) % n for start,l in zip((0,x,y),L) for j in range(l))

for L, ex in examples.items():
    wanted = {signature(runs(L,5,x,y,25),25,pairs): i for i,(x,y) in enumerate(ex)}
    counts = [0]*len(ex)
    for q in range(5,10):
        n = 5*q
        for x,y in product(range(n),repeat=2):
            if gcd(q,gcd(x,y)) != 1 or len({0,x%q,y%q}) != 2:
                continue
            D = runs(L,q,x,y,n)
            if len(set(D)) != 9:
                continue
            idx = wanted.get(signature(D,n,pairs))
            if idx is None:
                continue
            E = tuple(2*(z//q) + int(z%q != 0) for z in D)
            check_transfer(D,n,E,10)
            certify(E,10)
            counts[idx] += 1
    assert counts == [110]*len(ex)
    print("Previously positive signatures:",L,"transfers to m=10:",counts,flush=True)

# Full-cycle templates: let h be the order of the run step. This batch
# covers every shape with a full h-cycle and at most three occupied
# cosets of that cycle, not just shapes having at most three partial runs.
#
# For t occupied cosets fix the full cycle at 0 and its generator at 1/h
# in R/Z. Write points as u_i+j/h, u_0=0. Retain all triple equalities
# with their original winding numbers. The t distinct quotient positions
# h*u_i mod 1 stay distinct at a vertex maximizing their minimum circular
# gap. Eliminating the gap variable leaves rows from the triple equalities
# or differences of two quotient gaps. After scaling the u_i equations,
# their RHS are in (1/h)Z. Each row is in 3 times the convex hull of
# incidence vectors e_i-e_j (e_0=0). Maximal minors of the unscaled
# incidence vectors are 0 or +/-1. Thus the compressed cyclic order
# divides h*|det|, |det| <= 3**(t-1). The order-h cycle is unchanged.
# Enumerating k=n/h through 3**(t-1) includes all torsion branches.
def local_core(D,n):
    # All exact closed neighborhoods of a nonempty anchor are unions of
    # buckets from translates through one fixed point of that anchor.
    subs = [[0]*512 for _ in range(9)]
    w = {}
    host_id = {}
    for i,b in enumerate(D):
        ls = subs[i]
        for j,a in enumerate(D):
            bit = 1 << ((a-b)%n)
            for s in range(1<<j):
                ls[(1<<j)+s] = ls[s] | bit
        hi = host_id.setdefault(ls[-1],len(host_id))
        for z in ls:
            w[z] = w.get(z,0) | 1<<hi
    live = {0}
    for s in range(1,512):
        i = (s & -s).bit_length()-1
        if w[subs[i][s]].bit_count() >= 3:
            live.add(s)
    while any(s.bit_count() >= 3 for s in live):
        buckets = [set() for _ in host_id]
        for ls in subs:
            buckets[host_id[ls[-1]]].update(ls[s] for s in live)
        lengths = {}
        keep = {0}
        for s in live-{0}:
            i = (s & -s).bit_length()-1
            v = w[subs[i][s]]
            if v not in lengths:
                lengths[v] = len(set().union(*(buckets[j] for j in range(len(buckets))
                                              if (v>>j)&1)))
            if lengths[v] > 512:
                keep.add(s)
        if keep == live:
            return len(live)
        live = keep
    return 0  # a strict winner needs a triple by the supplied size-two bound

def small_image(D,h,k):
    n = h*k
    starts = sorted({z%k for z in D})
    assert starts[0] == 0
    t = len(starts)
    P = [(z//k,)+tuple(int(z%k == u) for u in starts[1:]) for z in D]
    seen, rel = {}, set()
    for I in triples:
        p = tuple(map(sum,zip(*(P[i] for i in I))))
        val = sum(D[i] for i in I)%n
        prev = seen.setdefault(val,p)
        if prev != p:
            rel.add(tuple(x-y for x,y in zip(p,prev)))
    for m in range(h,25,h):
        if m < 9:
            continue
        step = m//h
        for us in product(range(m), repeat=t-1):
            arg = (step,)+us
            if any(sum(x*y for x,y in zip(r,arg))%m for r in rel):
                continue
            E = tuple(sum(x*y for x,y in zip(p,arg))%m for p in P)
            if len(set(E)) == 9:
                check_transfer(D,n,E,m)
                return m,E

def compositions(s,l,h):
    if l == 1:
        if 1 <= s <= h:
            yield (s,)
        return
    for a in range(1,min(h,s-l+1)+1):
        for tail in compositions(s-a,l-1,h):
            yield (a,)+tail

failures = []
for t in (2,3):
    stats = Counter()
    compressed = Counter()
    for h in range(2,9):
        for k in range(t,3**(t-1)+1):
            n = h*k
            H = tuple(j*k for j in range(h))
            units = [u for u in range(1,n) if gcd(u,n)==1]
            seen = set()
            for cs in combinations(range(1,k),t-1):
                if gcd(k,*cs) != 1:
                    continue
                for sizes in compositions(9-h,t-1,h):
                    choices = [list(combinations(range(c,n,k),a)) for c,a in zip(cs,sizes)]
                    for blocks in product(*choices):
                        D = tuple(sorted(H+sum(blocks,())))
                        mask = sum(1<<z for z in D)
                        stats["labeled models"] += 1
                        if mask in seen:
                            continue
                        for u in units:
                            M = sum(1<<((u*z)%n) for z in D)
                            fullmask = (1<<n)-1
                            for b in H:
                                seen.add(((M<<b)&fullmask) | (M>>(n-b)))
                        if n <= 24:
                            certify(D,n)
                            stats["small"] += 1
                            continue
                        c = local_core(D,n)
                        if c == 0:
                            stats["direct"] += 1
                            continue
                        image = small_image(D,h,k)
                        if image is not None:
                            m,E = image
                            certify(E,m)
                            stats["transfer"] += 1
                            compressed[m] += 1
                        else:
                            failures.append((h,k,D,c))
                            stats["unresolved"] += 1
    print("occupied cosets",t,dict(stats),"transfer orders",dict(compressed),flush=True)

print("Unresolved representatives",len(failures),failures[:20])
print("Checked matrices",len(matrices),"SHA256 of sorted Python records",
      sha256(repr(sorted(matrices.items())).encode()).hexdigest())
key = next(iter(matrices))
print("Example m,D,columns:",*key,matrices[key])
```
