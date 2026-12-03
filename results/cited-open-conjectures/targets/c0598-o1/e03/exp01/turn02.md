```python
from collections import Counter
from itertools import product, permutations
from math import factorial
from pysat.solvers import Minisat22

q = 5
P = [x for x in product(range(q), repeat=4) if next((a for a in x if a), 0) == 1]
n = len(P)
index = {x:i for i,x in enumerate(P)}
bit = [1 << i for i in range(n)]
axes = [index[tuple(int(k == j) for k in range(4))] for j in range(4)]
inv = {a:pow(a, -1, q) for a in range(1,q)}
normbit = {}
for x in product(range(q), repeat=4):
    a = next((v for v in x if v), 0)
    if a:
        normbit[x] = bit[index[tuple(t*inv[a] % q for t in x)]]

def ids(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def orthobases(m, perp, prefix=()):
    while m:
        b = m & -m
        m ^= b
        i = b.bit_length()-1
        t = prefix + (i,)
        if len(t) == 4:
            yield t
        else:
            yield from orthobases(m & perp[i], perp, t)

# For any selected basis, the four dual projective points are forced by
# its four triples. In particular x^perp is spanned by selected points for
# each selected x (extend x to a basis). If x were isotropic, extend x
# inside x^perp to a selected triple: its sole perpendicular is occupied.
# Thus every selected point is anisotropic. Likewise any selected orthogonal
# partial basis extends: dual points of the complementary basis indices
# span its perpendicular. Hence every survivor has a selected orthobasis.
# In such coordinates each axis norm can be scaled to 1 or 2.
forms, models = {}, set()
for j in range(5):
    D = (1,)*(4-j) + (2,)*j
    gram = [[sum(a*b*d for a,b,d in zip(x,y,D)) % q for y in P] for x in P]
    perp = [sum(bit[i] for i,v in enumerate(row) if not v) for row in gram]
    diag = [gram[i][i] for i in range(n)]
    allow = sum(bit[i] for i,v in enumerate(diag) if v)
    ns = [v in (2,3) for v in diag]
    order = (sum(sum(ns[i] for i in t) == j for t in orthobases(allow,perp))
             * 16 * factorial(j) * factorial(4-j))
    forms[j] = gram, perp, diag, ns, order
    allowed = list(ids(allow))
    counts = Counter()
    with Minisat22() as sat:
        for i in range(n):
            if not diag[i]:
                sat.add_clause([-i-1])
        for i in axes:
            sat.add_clause([i+1])
        for t,i in enumerate(allowed):
            for u in range(t+1,len(allowed)):
                h = allowed[u]
                common = allow & perp[i] & perp[h] & ~(bit[i] | bit[h])
                for k in allowed[u+1:]:
                    w = common & perp[k] & ~bit[k]
                    sat.add_clause([-i-1,-h-1,-k-1] + [v+1 for v in ids(w)])
        while sat.solve():
            m = sum(bit[a-1] for a in sat.get_model() if 1 <= a <= n)
            assert all(m & bit[i] for i in axes)
            models.add((j,m))
            counts[m.bit_count()] += 1
            sat.add_clause([-i-1 if m & bit[i] else i+1 for i in allowed])
    print("nonsquare axes", j, "|O|", order, "fixed-basis models by size",
          sorted(counts.items()), flush=True)

def transports(j,m):
    gram,perp,diag,ns,_ = forms[j]
    members = list(ids(m))
    # Coefficient along an orthogonal axis scaled to have norm 1 or 2.
    coef = {}
    for i in members:
        d = 2 if ns[i] else 1
        a = next(a for a in inv if a*a*diag[i] % q == d)
        coef[i] = [gram[i][h]*inv[a*diag[i] % q] % q for h in members]
    for t in orthobases(m,perp):
        sq = tuple(i for i in t if not ns[i])
        nonsq = tuple(i for i in t if ns[i])
        for left in permutations(sq):
            for right in permutations(nonsq):
                coords = list(zip(*(coef[i] for i in left+right)))
                for signs in product((1,-1), repeat=4):
                    image = sum(normbit[tuple(a*s % q for a,s in zip(x,signs))]
                                for x in coords)
                    yield len(nonsq), image

unseen = models.copy()
totals, orbits, connected = Counter(), Counter(), []
while unseen:
    j,m = min(unseen)
    images = Counter(transports(j,m))
    assert images.keys() <= unseen and (j,m) in images
    unseen.difference_update(images)
    _,perp,_,_,order = forms[j]
    aut = images[j,m]
    assert order % aut == 0
    size = m.bit_count()
    key = (j % 2, size)
    totals[key] += order // aut
    orbits[key] += 1
    reached = m & -m
    while True:
        grown = reached
        for i in ids(reached):
            grown |= m & ~perp[i] & ~bit[i]
        if grown == reached:
            break
        reached = grown
    if reached == m:
        connected.append((j,hex(m),order//aut,[P[i] for i in ids(m)]))

print("q=5 subset counts ((det nonsquare,size),count):",sorted(totals.items()))
print("q=5 isometry orbits:",sorted(orbits.items()))
print("q=5 connected representatives:",connected)
```
