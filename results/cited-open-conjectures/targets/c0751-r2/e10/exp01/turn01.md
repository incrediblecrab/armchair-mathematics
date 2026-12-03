```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import gcd, prod, comb
from sympy import isprime, primitive_root

# Work with V(t)=[1,t,t^2,t^3+z^c/t], t=z^j. This is obtained from
# W_j by a fixed complex change of basis and individual projective scaling.
# Evaluate cyclotomic integers at EVERY primitive n-th root modulo p.
# If all evaluations vanish, the integer is divisible by p in Z[z].
# If all its complex conjugates have magnitude < p, this implies it is zero
# (take the norm). Bounds for the particular tests are given below.
L = 21840
p = ((10**9 // L) + 1) * L + 1
while not isprime(p):
    p += L
g = int(primitive_root(p))
print("splitting prime, generator:", p, g, flush=True)

def run(n, c):
    z = pow(g, (p-1)//n, p)
    roots = [[pow(z, j*k, p) for j in range(n)]
             for k in range(1, n) if gcd(k,n) == 1]
    sites = range(n)
    bit = [1 << i for i in sites]
    def mask(s):
        return sum(bit[i] for i in s)
    def quart(T):
        return tuple(sorted((*T, (c-sum(T)) % n)))
    triples = list(combinations(sites, 3))
    planes = sorted({quart(T) for T in triples})
    lookup = {R:i for i,R in enumerate(planes)}
    support = [mask(set(R)) for R in planes]

    # Evaluating the monic plane covector at V(t) gives prod(t-r)/t.
    # Each such integral evaluation has conjugates bounded by 16.
    E = [[tuple(prod(w[j]-w[r] for r in R) * w[-j % n] % p
                for w in roots) for j in sites] for R in planes]
    @lru_cache(None)
    def normalized(h, a):
        inv = tuple(pow(v, -1, p) for v in E[h][a])
        return [tuple(x*y % p for x,y in zip(row,inv)) for row in E[h]]

    pairs = list(combinations(sites, 2))
    eid = {ij:e for e,ij in enumerate(pairs)}
    ep = [1 << e for e in range(len(pairs))]
    quad_tests = []
    for R in planes:
        if len(set(R)) != 4:
            continue
        i = R[0]
        for j in R[1:]:
            k,l = sorted(set(R)-{i,j})
            # In the conic projection [1,t,t^2], line kl has evaluation
            # (t-t_k)(t-t_l). Projection is injective on the spanned plane.
            ratio = tuple((w[i]-w[k])*(w[i]-w[l]) *
                          pow((w[j]-w[k])*(w[j]-w[l]) % p,-1,p) % p
                          for w in roots)
            quad_tests.append((i,j,eid[i,j],eid[k,l],ratio))

    def direction_classes(H):
        parent = list(range(len(pairs)))
        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a
        for i,j,e,f,r in quad_tests:
            if H[i][0] != H[j][0]*r[0] % p:
                continue
            if all(x == y*t % p for x,y,t in zip(H[i],H[j],r)):
                u,v = find(e),find(f)
                if u != v:
                    parent[u] = v
        blocks = defaultdict(int)
        for e,(i,j) in enumerate(pairs):
            # Pairs with sites at infinity are not affine secants and must
            # not bridge classes. See the filtering in the call below.
            if H[i] is not None and H[j] is not None:
                blocks[find(e)] |= ep[e]
        return tuple(blocks.values())

    # Avoid any possible connections through omitted sites at infinity.
    def finite_classes(H, zero):
        if not zero:
            return direction_classes(H)
        parent = list(range(len(pairs)))
        def find(e):
            while e != parent[e]:
                parent[e] = parent[parent[e]]
                e = parent[e]
            return e
        for i,j,e,f,r in quad_tests:
            k,l = pairs[f]
            if zero & (bit[i]|bit[j]|bit[k]|bit[l]):
                continue
            if H[i][0] == H[j][0]*r[0] % p and all(
                    x == y*t % p for x,y,t in zip(H[i],H[j],r)):
                parent[find(e)] = find(f)
        blocks = defaultdict(int)
        for e,(i,j) in enumerate(pairs):
            if not zero & (bit[i]|bit[j]):
                blocks[find(e)] |= ep[e]
        return tuple(blocks.values())

    # Only use genuine real symmetries preserving this phase.
    perms = [tuple((sg*j+k) % n for j in sites)
             for sg in (1,-1) for k in sites if (4*k-(1-sg)*c) % n == 0]
    seen = set()
    jobs = defaultdict(list)
    for I in combinations(sites, 12):
        M = mask(I)
        if M in seen:
            continue
        orbit = {mask(s[j] for j in I) for s in perms}
        seen.update(orbit)
        a,b,x = I[:3]
        P = lookup[quart((a,b,x))]
        d = next(j for j in I if not support[P] & bit[j])
        es = sum(ep[eid[ij]] for ij in combinations(I,2))
        jobs[a,b,x,d].append((M,es,len(orbit)))
    assert len(seen) == comb(n,12)

    stats = Counter()
    best_single = best_odd = 67
    examples = []
    for (a,b,x,d),masks in jobs.items():
        P,Q = lookup[quart((a,b,x))],lookup[quart((a,b,d))]
        Pd = normalized(P,d)
        cache = {}
        for M,es,weight in masks:
            stats["representatives"] += 1
            stats["subsets"] += weight
            SP,SQ = M & support[P], M & support[Q]
            S = [h for h,s in enumerate(support) if (s&M).bit_count() >= 3]
            left = defaultdict(list)
            for h in S:
                if not support[h] & SP:
                    A = normalized(h,a)
                    left[A[b]].append((h,A))
            used = set()
            valid = 0
            for k in S:
                if support[k] & SQ:
                    continue
                B = normalized(k,a)
                for h,A in left.get(B[b], ()):
                    if h == k:
                        continue  # intersection is the spanned mate itself
                    # In the dual, PP' and QQ' intersect iff their mates
                    # normalized at a agree at b: P,Q span the annihilator
                    # of a,b. The lines cannot coincide since H(a)=1.
                    # At x in P, H(x)=A(x); at d in Q, H(d)=B(d).
                    key = (A[b],A[x],B[d])
                    if key in used:
                        continue
                    used.add(key)
                    if key not in cache:
                        diff = tuple((u-v) % p for u,v in zip(B[d],A[d]))
                        H = [tuple((u+v*t) % p for u,v,t in zip(A[j],Pd[j],diff))
                             for j in sites]
                        zero = mask(j for j in sites if not any(H[j]))
                        cache[key] = [H,zero,None]
                    data = cache[key]
                    H,zero,blocks = data
                    if zero & M:
                        continue
                    # Clearing the common unit denominator E[P,d]E[h,a]E[k,a]
                    # gives H_j with conjugates bounded by 3*16^3. Thus
                    # site tests and chord tests (bound 8*3*16^3) are exact.
                    # Key components are individual evaluation ratios; their
                    # equality tests after clearing denominators have bound 512.
                    if blocks is None:
                        data[2] = blocks = finite_classes(H,zero)
                    valid += 1
                    freq = Counter((s&es).bit_count() for s in blocks)
                    assert sum(k*v for k,v in freq.items()) == 66
                    singles = freq[1]
                    odd = sum(v for k,v in freq.items() if k%2)
                    best_single = min(best_single,singles)
                    best_odd = min(best_odd,odd)
                    if not singles:
                        stats["no_sole_pair"] += weight
                    if not odd:
                        stats["line_even"] += weight
                        if len(examples) < 10:
                            examples.append((tuple(j for j in sites if M&bit[j]),
                                             (a,b,x,d),planes[h],planes[k]))
            stats["valid_subset_chart_pairs"] += weight*valid
            if valid:
                stats["subsets_with_chart"] += weight
    print((n,c), dict(stats), "min(sole,odd)", (best_single,best_odd)
          if best_single != 67 else None, "line-even examples", examples, flush=True)

for n in range(12,17):
    for c in range(gcd(4,n)):
        run(n,c)
```
