```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from math import lcm

# Exactly one missing pair, N=100,...,105. A mixed forbidden trace has
# width 91, so normalize the missing trace to 00 by complementation.
# Branch in decreasing fiber size. The first two sizes are >=34 and
# >=33, respectively; the preceding container enumeration shows that
# both fibers are contained in complete 7-point layers of rank 3 or 4.
bulk = range(128)
tags = (1, 2, 3)
layers = {r: tuple(x for x in bulk if x.bit_count() == r) for r in (3, 4)}
def bits(xs):
    return sum(1 << x for x in xs)
def elems(v):
    while v:
        b = v & -v
        yield b.bit_length()-1
        v -= b
def inc(x,y):
    return (x & y) not in (x,y)

# Enumerate all maximal containers for the third fiber (size >=30).
adj = [bits(y for y in bulk if inc(x,y)) for x in bulk]
chains = [[0]]
for i in range(7):
    chains = [d for c in chains for d in
              ([c+[c[-1]|1<<i]] + ([[x|1<<i for x in c[:-1]]] if len(c)>1 else []))]
cover = [bits(c) for c in chains]
containers = []
def bk(F,P,X):
    n = F.bit_count()
    if n+P.bit_count()<30 or n+sum(bool(c&P) for c in cover)<30:
        return
    if not P:
        if not X:
            containers.append(F)
        return
    pivot = max(elems(P|X), key=lambda x:(P&adj[x]).bit_count())
    Z = P & ~adj[pivot]
    while Z:
        b = Z & -Z
        Z -= b
        x = b.bit_length()-1
        bk(F|b,P&adj[x],X&adj[x])
        P -= b
        X |= b
        if n+P.bit_count()<30:
            break
bk(0,(1<<128)-1,0)
print("third-fiber maximal containers", sorted(Counter(v.bit_count() for v in containers).items()),flush=True)
assert len(containers)==469+42+70+2

def canon(holes1,holes2):
    # Simultaneous coordinate permutations preserve the two hole colors.
    return min(tuple(sorted(sum(((h>>i)&1)<<j for j,h in enumerate(holes1+hs))
                            for i in range(7))) for hs in permutations(holes2))
@lru_cache(None)
def first_two(r,s,n,m):
    L,M = layers[r],layers[s]
    H = L[:35-n]  # 0 or 1 hole: transitive
    A = bits(x for x in L if x not in H)
    seen, ans = set(), []
    for K in combinations(M,35-m):
        key = canon(H,K)
        if key not in seen:
            seen.add(key)
            ans.append((A,bits(x for x in M if x not in K)))
    return ans

@lru_cache(None)
def permitted(a,p,q):
    # Remaining points at tag q incomparable with every fixed point at p.
    if p&q not in (p,q):
        return (1<<128)-1
    return bits(y for y in bulk if all(not ((p&q==p and x&y==x) or
                                            (p&q==q and x&y==y)) for x in elems(a)))

def subs(s):
    u = s
    while True:
        yield u
        if not u:
            break
        u = (u-1)&s
probes = []
for s in range(512):
    if s.bit_count() not in (3,4):
        continue
    cells = tuple(bits(x for x in range(512) if x&s==u) for u in subs(s))
    probes.append((s,s.bit_count(),cells,(1<<s)|(1<<(511^s))))

@lru_cache(maxsize=60000)
def certify(fixed,ext,holes):
    # Family is fixed plus any subfamily of ext deleting exactly holes.
    # Charge a lost trace equally to ALL its realizers in ext. Only
    # traces without a fixed witness and costing <=holes can be lost.
    full = fixed|ext
    den = lcm(*range(1,holes+1)) if holes else 1
    costs = Counter()
    h3 = h4 = anchors = 0
    for s,k,cells,anchor in probes:
        vulnerable = []
        for c in cells:
            if fixed&c:
                continue
            v = ext&c
            if not v:
                break
            if v.bit_count()<=holes:
                vulnerable.append(v)
        else:
            if k==3:
                h3 += 1
                w = 48
            else:
                h4 += 1
                anchored = bool(full&anchor)
                anchors += anchored
                w = 14*(1+anchored)
                if anchored and not fixed&anchor:
                    v = ext&anchor
                    if v.bit_count()<=holes:
                        for x in elems(v):
                            costs[x] += 14*den//v.bit_count()
            for v in vulnerable:
                for x in elems(v):
                    costs[x] += w*den//v.bit_count()
    loss = sum(sorted(costs.values(),reverse=True)[:holes])//den
    return 48*h3 + 14*(h4+anchors) - loss

for N in range(105,99,-1):
    ct = Counter()
    worst = None
    worst_case = None
    # Root pair swap makes the order of its two singleton tags immaterial.
    for p,q,r in permutations(tags):
        if (p,q,r).index(1)>(p,q,r).index(2):
            continue
        for n in range((N+2)//3,36):
            for m in range((N-n+1)//2,n+1):
                t = N-n-m
                if not 30<=t<=m:
                    continue
                for i,j in product((3,4),repeat=2):
                    for A,B in first_two(i,j,n,m):
                        if B & ~permitted(A,p,q):
                            continue
                        fixed = (A<<(128*p)) | (B<<(128*q))
                        ok = permitted(A,p,r) & permitted(B,q,r)
                        if ok.bit_count()<t:
                            continue
                        cand = {C&ok for C in containers if (C&ok).bit_count()>=t}
                        # Every third fiber lies in some listed intersection.
                        # Drop any covered intersection, without dropping
                        # any hole pattern in the remaining containers.
                        maximal = []
                        for C in sorted(cand,key=int.bit_count,reverse=True):
                            if all(C&v!=C for v in maximal):
                                maximal.append(C)
                        for C in maximal:
                            holes = C.bit_count()-t
                            margin = 756+63*35-84*N+certify(fixed,C<<(128*r),holes)
                            ct["container branches"] += 1
                            ct["not closed by charge"] += margin<0
                            if worst is None or margin<worst:
                                worst = margin
                                worst_case = ((p,q,r),(n,m,t),(i,j),holes)
    print("N",N,"minimum certified 14(6D9-t4)",worst,"branch",worst_case,
          "counts",dict(ct),flush=True)
```
