```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
from hashlib import sha256

# In K12 distinguish a,b,c. The matchings containing ab induce a K10
# design on c + Y; those containing ac induce one on b + Y, |Y|=9.
# Their punctured designs on Y cannot cover a common triple.
Y = tuple(range(9))
def matchings(v):
    if not v:
        yield ()
    else:
        for j in range(1, len(v)):
            for m in matchings(v[1:j] + v[j+1:]):
                yield ((v[0], v[j]),) + m

edges8 = list(combinations(range(8), 2))
M = list(matchings(tuple(range(8))))
mid = {m:i for i,m in enumerate(M)}
masks = [sum(1 << edges8.index(e) for e in m) for m in M]
through = [[i for i,u in enumerate(masks) if u >> e & 1] for e in range(28)]

def factors(left, chosen):
    if not left:
        yield tuple(sorted(chosen))
        return
    e = (left & -left).bit_length() - 1
    for i in through[e]:
        if masks[i] & left == masks[i]:
            yield from factors(left ^ masks[i], chosen + (i,))

F = sorted(factors((1 << 28)-1, ()))
fid = {f:i for i,f in enumerate(F)}
assert len(M) == 105 and len(F) == len(fid) == 6240

swaps = []
for k in range(7):
    p = list(range(8))
    p[k],p[k+1] = p[k+1],p[k]
    swaps.append([mid[tuple(sorted(tuple(sorted((p[u],p[v]))) for u,v in m))]
                  for m in M])
unseen = set(range(len(F)))
branches = []
while unseen:
    root = min(unseen)
    unseen.remove(root)
    stack, size = [root], 0
    while stack:
        i = stack.pop()
        size += 1
        for s in swaps:
            j = fid[tuple(sorted(s[m] for m in F[i]))]
            if j in unseen:
                unseen.remove(j)
                stack.append(j)
    branches.append((root,size))
print("K8 branches (lexicographic index, labeled orbit size):", branches, flush=True)

# A K10 design is nine K8 factorizations: slot i selects the matchings
# containing the edge from the distinguished point to i. Within each
# slot every required pair involving that edge is already covered.
# Across slots it remains to cover the 378 finite disjoint edge pairs.
# Each slot covers 42, so pairwise disjointness suffices.
contains = [0]*len(M)
for i,f in enumerate(F):
    for m in f:
        contains[m] |= 1 << i

def incidence(t):
    ids, rows, bits = {}, [], []
    for i in Y:
        v = tuple(k for k in Y if k != i)
        rm = []
        bm = {}
        for m,h in enumerate(M):
            image = tuple((v[u],v[w]) for u,w in h)
            rr = tuple(ids.setdefault(q,len(ids)) for q in combinations(image,t))
            rm.append(rr)
            for r in rr:
                bm[r] = bm.get(r,0) | contains[m]
        rows.append(rm)
        bits.append(bm)
    # [i][j][m]: factorizations at j sharing a finite t-edge row with m at i
    bad = [[[reduce(or_, (bits[j].get(r,0) for r in rr), 0)
             for rr in rows[i]] for j in Y] for i in Y]
    return len(ids), bad

npairs,P = incidence(2)
ntriples,Q = incidence(3)
assert (npairs,ntriples) == (378,1260)
ALL = (1 << len(F))-1

@lru_cache(maxsize=32000)
def ban(i,j,f):
    b = P[i][j]
    return reduce(or_, (b[m] for m in F[f]), 0)

def search(domains, assignment, nodes):
    nodes[len(assignment)] += 1
    if not domains:
        yield tuple(dict(assignment)[i] for i in Y)
        return
    i,d = min(domains, key=lambda it: (it[1].bit_count(),it[0]))
    rest = [(j,s) for j,s in domains if j != i]
    while d:
        bit = d & -d
        d ^= bit
        f = bit.bit_length()-1
        new = [(j,s & ~ban(i,j,f)) for j,s in rest]
        if all(s for _,s in new):
            yield from search(new, assignment+((i,f),), nodes)

total = compatible = 0
for root,size in branches:
    nodes, secondnodes, domainmins = Counter(), Counter(), Counter()
    count = possible = 0
    digest = sha256()
    examples = []
    for sol in search([(i,1 << root if i == 0 else ALL) for i in Y], (), nodes):
        count += 1
        digest.update(b''.join(f.to_bytes(2,'little') for f in sol))
        domains = []
        for j in Y:
            blocked = 0
            for i,f in enumerate(sol):
                for m in F[f]:
                    blocked |= Q[i][j][m]
            domains.append((j, ALL & ~blocked))
        domainmins[min(s.bit_count() for _,s in domains)] += 1
        witness = next(search(domains, (), secondnodes), None)
        if witness is not None:
            possible += 1
            if len(examples) < 2:
                examples.append((sol,witness))
    total += size*count
    compatible += size*possible
    print("root",root,"first completions",count,"tree levels",sorted(nodes.items()),
          "sha256",digest.hexdigest(),"second minimum-domain histogram",sorted(domainmins.items()),
          "second tree levels",sorted(secondnodes.items()),"compatible first designs",possible,
          "paired examples",examples,flush=True)
print("All labeled K10 designs:",total,
      "admitting any compatible second K10 on the shared nine vertices:",compatible)
```
