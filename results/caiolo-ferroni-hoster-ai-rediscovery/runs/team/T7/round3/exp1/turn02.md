```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb

r = 6
core = {1, 2, 3, 4, 5, 8, 16, 32, 62}
unused = sorted(set(range(1, 64)) - core)
group = []
for ab in permutations((1, 2)):
    for tail in permutations((3, 4, 5)):
        p = (0,) + ab + tail
        group.append([sum(1 << p[i] for i in range(6) if v >> i & 1)
                      for v in range(64)])

ann = [sum(1 << w for w in range(64) if (w & v).bit_count() % 2 == 0)
       for v in range(64)]

def D(p):
    return p[1]**2 - 4*p[0]*p[2]

def chow(g):
    return tuple(sum(a*comb(5-2*i, j-i) for i,a in enumerate(g)
                     if 0 <= j-i <= 5-2*i) for j in range(6))

def profiles(cols, independent):
    top = (1 << len(cols)) - 1
    perp = [ann[0]] * (top + 1)
    closure = {ann[0]: 0}
    for s in range(1, top+1):
        bit = s & -s
        u = perp[s ^ bit] & ann[cols[bit.bit_length()-1]]
        perp[s] = u
        # The closure is the largest subset with this annihilator.
        closure[u] = s

    rank = {f: 7-u.bit_count().bit_length() for u,f in closure.items()}
    lower = {f: [] for f in rank}
    for f in rank:
        left = top ^ f
        while left:
            bit = left & -left
            h = closure[perp[f | bit]]
            assert rank[h] == rank[f]+1 and ((h^f) & -(h^f)) == bit
            lower[h].append((f, bit))
            left &= ~h

    @cache
    def prefix(f, right_label, right_ascent):
        if not f:
            return (1, 0, 0)
        a = b = c = 0
        for e,label in lower[f]:
            up = label < right_label
            if up and right_ascent:
                continue
            u,v,w = prefix(e, label, up)
            if up:
                assert w == 0
                b += u
                c += v
            else:
                a += u
                b += v
                c += w
        return a,b,c

    counts, witness = Counter(), {}
    for h,final in lower[top]:
        for f,penult in lower[h]:
            if penult > final:
                p = prefix(f, penult, False)
                if any(p):
                    counts[p] += 1
                    witness.setdefault(p, (f, h))
    prefix.cache_clear()
    g = tuple(sum(n*p[i] for p,n in counts.items()) for i in range(3))
    if independent:
        # Compare whole coefficient vectors via Propositions 4.6 and 4.7.
        aug = {}
        for f in sorted(rank, key=rank.get):
            a = [int(f == 0)] + [0]*rank[f]
            for e,z in aug.items():
                if e & f != e:
                    continue
                d = rank[f] - rank[e]
                for i,zi in enumerate(z):
                    for j in range(d+1):
                        a[i+j] -= (-1)**d * zi
            aug[f] = a
        H = [0]*7
        for f,z in aug.items():
            d = 6 - rank[f]
            for i,zi in enumerate(z):
                H[i+d] += (-1)**d * zi
        assert tuple(H) == chow(g) + (0,)
    return g, counts, witness

tally = Counter()
first = None
worst = None
for k in range(3):
    for ext in combinations(unused, k):
        rep = all(ext <= tuple(sorted(p[v] for v in ext)) for p in group)
        cols = sorted(core | set(ext))
        g, ns, witness = profiles(cols, ext in ((), (6,), (6,7)))
        value = 16*g[0] - 4*g[1] + g[2]  # 16 G(-1/4)
        if worst is None or value > worst[0]:
            worst = (value, ext, g)
        failed = False
        realized = None
        for p,q in combinations(sorted(ns), 2):
            A, C = D(q), D(p)
            B = 2*p[1]*q[1] - 4*(p[0]*q[2] + p[2]*q[0])
            if min(A,C)<0 or (B<0 and B*B>4*A*C):
                failed = True
                n,m = ns[p], ns[q]
                mix = tuple(n*a+m*b for a,b in zip(p,q))
                if D(mix) < 0 and realized is None:
                    realized = (p, q, n, m, mix)
        for scope in (("labeled","rep") if rep else ("labeled",)):
            tally[k,scope,"total"] += 1
            tally[k,scope,"incompatible"] += failed
            tally[k,scope,"at actual multiplicities"] += realized is not None
        if realized and first is None:
            p,q,n,m,mix = realized
            def decode(pair):
                return tuple(tuple(v for i,v in enumerate(cols) if f >> i & 1) for f in pair)
            first = (ext,p,decode(witness[p]),q,decode(witness[q]),n,m,mix,D(mix),g,chow(g),D(g))
        if ext == (6,):
            p,q = (0,1,8),(4,33,9)
            print("extension (6,): G,H*,D, multiplicities of P and Q:",
                  g, chow(g), D(g), ns[p], ns[q], flush=True)

for k in range(3):
    for scope in ("rep","labeled"):
        print(k, scope, {m:tally[k,scope,m] for m in
                         ("total","incompatible","at actual multiplicities")})
print("first negative two-profile subsum with actual multiplicities:", first)
print("maximum 16 G(-1/4), extension, gamma:", worst)
```
