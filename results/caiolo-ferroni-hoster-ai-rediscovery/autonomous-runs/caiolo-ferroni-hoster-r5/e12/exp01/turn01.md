```python
from collections import defaultdict, Counter
from functools import cache
from itertools import permutations
from math import prod
from tempfile import NamedTemporaryFile
from time import monotonic
import json

R = 24
types, ranks, index = [], [], {}
for r in range(R + 1):
    for d in range(r // 2 + 1):
        p = r - 2*d
        for a in range(p // 3 + 1):
            for b in range(a, (p-a)//2 + 1):
                dims = (d+a, d+b, d+p-a-b)
                i = len(types)
                types.append((d, *dims))
                ranks.append(r)
                for perm in set(permutations(dims)):
                    index[d, *perm] = i

def sweep(q, out):
    @cache
    def G(n, k):
        if not 0 <= k <= n:
            return 0
        if k == 0 or k == n:
            return 1
        return G(n-1, k-1) + q**k * G(n-1, k)

    @cache
    def extensions(n, d, s):
        return [(s+j, G(n-d, j)*q**((d-s)*j)) for j in range(n-d+1)]

    gl = [prod(q**g-q**j for j in range(g)) for g in range(R//2+1)]

    @cache
    def traces(d):
        rows = []
        for t in range(d+1):
            h = d-t
            for a in range(h+1):
                for b in range(h-a+1):
                    ab = G(d,t)*G(h,a)*G(h-a,b)*q**(a*b)
                    for c in range(h-max(a,b)+1):
                        # g = dim(C intersect (A+B)); this intersection is
                        # the graph of an isomorphism between two g-spaces.
                        ways = sum(
                            G(a,g)*G(b,g)*gl[g]*G(h-a-b,c-g)
                            * q**((a+b-g)*(c-g))
                            for g in range(max(0,c-(h-a-b)), min(a,b,c)+1)
                        )
                        if ways:
                            rows.append((t,t+a,t+b,t+c,ab*ways))
        return rows

    # Pack nonnegative integer coefficients as base-2^bits digits.
    # Each rank-set has at most as many flags as the full ambient flag count.
    # In the inverse expansion each composition contributes at x=1 a
    # product of (gap+1)'s <= 2^R, and there are at most 2^R compositions.
    bits = (4**R * prod(G(j,1) for j in range(1,R+1))).bit_length()
    base = 1 << bits
    mask = base-1
    F = [1]  # F = H* C^{-1}, where C_st = (-x)^rank(s,t)
    mu = [1]
    tested = Counter()
    for i, (d,n1,n2,n3) in enumerate(types[1:], 1):
        r = ranks[i]
        counts = defaultdict(int)
        for t,s1,s2,s3,weight in traces(d):
            e2, e3 = extensions(n2,d,s2), extensions(n3,d,s3)
            for w1,v1 in extensions(n1,d,s1):
                v = weight*v1
                for w2,v2 in e2:
                    vv = v*v2
                    for w3,v3 in e3:
                        counts[index[t,w1,w2,w3]] += vv*v3

        assert counts.pop(i) == 1 and counts[0] == 1
        atoms = sum(m for j,m in counts.items() if ranks[j] == 1) + (r == 1)
        assert atoms == sum(G(n,1) for n in (n1,n2,n3))
        mu.append(-sum(m*mu[j] for j,m in counts.items()))
        z = [0]*(r+1)
        for j,m in counts.items():
            k = r-ranks[j]
            assert k > 0
            z[k] += m*F[j]
        for k in range(2,r+1,2):
            z[k] = -z[k]

        # From the defining inverse, F^{-1}_{st}=(-1)^k[1+x+...+x^k].
        # Thus H*_i = sum_k z_k [1+x+...+x^(k-1)] and F_i adds sum_k z_k x^k.
        shifted = sum(v << (k*bits) for k,v in enumerate(z))
        packed, rem = divmod(shifted-sum(z), mask)
        assert rem == 0 and packed > 0
        F.append(packed+shifted)
        h = [(packed >> (j*bits)) & mask for j in range(r)]
        assert packed >> (r*bits) == 0 and h == h[::-1]
        assert h[0] == (-1)**r * mu[i]
        if (d,n1,n2,n3) == (1,1,1,1):
            assert h == [2,2]
        if d and r >= 9:
            out.write(json.dumps([q,d,n1,n2,n3,h], separators=(',',':'))+'\n')
            tested[r] += 1
            if (q,d,n1,n2,n3) == (2,2,3,4,5):
                print("anchor H*, ascending:", h, flush=True)
    out.flush()
    return tested

start = monotonic()
with NamedTemporaryFile(mode="w", dir=".", prefix="dual_chow_triples_",
                       suffix=".jsonl", delete=False) as out:
    print("Exact polynomial data:", out.name, flush=True)
    for q in (2,3,4,5):
        counts = sweep(q, out)
        print("q =", q, "polynomials =", sum(counts.values()),
              "counts, ranks 9..24 =", list(counts.values()),
              "elapsed seconds =", round(monotonic()-start,1), flush=True)
```
